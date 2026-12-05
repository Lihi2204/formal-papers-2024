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

public import Papers.arxiv_2408_04984.BreakEven
public import Papers.arxiv_2408_04984.CurveOrdering
public import Papers.arxiv_2408_04984.Defs
public import Papers.arxiv_2408_04984.Dynamics
public import Papers.arxiv_2408_04984.Equilibria
public import Papers.arxiv_2408_04984.EquilibriaClassification
public import Papers.arxiv_2408_04984.EquilibriaExistence
public import Papers.arxiv_2408_04984.EquilibriaMultiplicity
public import Papers.arxiv_2408_04984.JacobianStability
public import Papers.arxiv_2408_04984.RootAnalysis
public import Papers.arxiv_2408_04984.SimpleZeros
public import Papers.arxiv_2408_04984.StabilityBoundary
public import Papers.arxiv_2408_04984.SteadyStateClassification

/-!
# Stability of Coexistence Equilibria and Summary of `\label{propstab}`

Formalizes the exact Hurwitz stability equivalences, 4D/8D local exponential and asymptotic
stability (`IsBranchLES`), and nonlinear Lyapunov instability (`IsBranchUnstable`) for the five
remaining steady-state families (`\mathcal{E}_{10}^{10}`, `\mathcal{E}_{10}^{11}`,
`\mathcal{E}_{01}^{01}`, `\mathcal{E}_{01}^{11}`, `\mathcal{E}_{11}^{11}` and their 8D lifts
`\mathcal{F}_{ij}^{kl}`), together with the combined `\label{propstab}` / `\label{TableCondStab}`
characterization (`HFH-24-08-09.tex`, `arXiv:2408.04984v1`), under standard Lean axioms.

## Formalization Notes

* In `\label{TableCondStab}` (`HFH-24-08-09.tex`, lines 530, 534, 538, 540, 542, 544), the
  printed stability inequalities for `\mathcal{E}_{00}^{01}`, `\mathcal{E}_{00}^{11}`,
  `\mathcal{E}_{10}^{11}`, `\mathcal{E}_{01}^{01}`, `\mathcal{E}_{01}^{11}`, and
  `\mathcal{E}_{11}^{11}` omit the strict non-fold conditions `D < D_2^m` (respectively
  `D < D_1^m`), at which the corresponding Jacobian diagonal entry `a_{44}` or `a_{22}` vanishes
  and the steady state fails Hurwitz stability. Each exact `isHurwitzStable_jacobian4D_*_iff`
  theorem below includes the sharp strict condition `op.D < op.r₂ * μ₂ s₂m` or
  `op.D < op.r₁ * μ₂ s₂m`.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Diagonal Sign Helpers for Coexistence Jacobian Entries -/

section DiagHelpers

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma diag0_lt_iff_zero (h₁ : IsMonoGrowth μ₁ m₁) {x : State4} (hx0 : x11R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 0 0 < 0 ↔ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ := by
  rw [jacobian4D_zero_zero_of_eq_zero hx0, sub_neg, lambda1One_def]
  exact (lt_lambda1_iff_apply_lt h₁ op.s1In_nonneg op.D₁_pos).symm

private lemma diag0_pos_iff_zero (h₁ : IsMonoGrowth μ₁ m₁) {x : State4} (hx0 : x11R x = 0) :
    0 < jacobian4D sc op μ₁ μ₂ x 0 0 ↔ lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  rw [jacobian4D_zero_zero_of_eq_zero hx0, sub_pos, lambda1One_def]
  exact (lambda1_lt_iff_apply_gt h₁ op.s1In_nonneg op.D₁_pos).symm

private lemma diag2_lt_iff_zero (h₁ : IsMonoGrowth μ₁ m₁) {x : State4} (hx2 : x12R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 2 2 < 0 ↔ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁ := by
  rw [jacobian4D_two_two_of_eq_zero hx2, sub_neg, lambda1Two_def]
  exact (lt_lambda1_iff_apply_lt h₁ op.s1In_nonneg op.D₂_pos).symm

private lemma diag2_pos_iff_zero (h₁ : IsMonoGrowth μ₁ m₁) {x : State4} (hx2 : x12R x = 0) :
    0 < jacobian4D sc op μ₁ μ₂ x 2 2 ↔ lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  rw [jacobian4D_two_two_of_eq_zero hx2, sub_pos, lambda1Two_def]
  exact (lambda1_lt_iff_apply_gt h₁ op.s1In_nonneg op.D₂_pos).symm

private lemma diag0_neg_of_pos (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx11 : 0 < x11R x) :
    jacobian4D sc op μ₁ μ₂ x 0 0 < 0 := by
  rw [jacobian4D_zero_zero_of_isReducedEq_pos h₁ hx hx11]
  have hs := s11_pos_of_isReducedEq_pos h₁ hx hx11
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr sc.k₁_pos)
    (h₁.deriv_pos hs)) hx11

private lemma diag1_lt_iff_zero (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx1 : x21R x = 0) (hx0 : 0 ≤ x11R x) :
    jacobian4D sc op μ₁ μ₂ x 1 1 < 0 ↔
      ((op.s2In + sc.k₂ * x11R x : ℝ) : WithTop ℝ) ∉
        Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) := by
  rw [jacobian4D_one_one_of_eq_zero hx1 hx0, sub_neg, lambda21One_def, lambda22One_def]
  exact (notMem_Icc_lambda2_iff_apply_lt h₂
    (add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx0)) op.D₁_pos).symm

private lemma diag1_pos_iff_zero (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx1 : x21R x = 0) (hx0 : 0 ≤ x11R x) :
    0 < jacobian4D sc op μ₁ μ₂ x 1 1 ↔
      lambda21One op μ₂ s₂m < ((op.s2In + sc.k₂ * x11R x : ℝ) : WithTop ℝ) ∧
        ((op.s2In + sc.k₂ * x11R x : ℝ) : WithTop ℝ) < lambda22One op μ₂ s₂m := by
  rw [jacobian4D_one_one_of_eq_zero hx1 hx0, sub_pos, lambda21One_def, lambda22One_def]
  exact lt_apply_iff_btwn_lambda2 h₂
    (add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx0)) op.D₁_pos

private lemma diag1_lt_iff_pos (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx21 : 0 < x21R x)
    (hs2m : op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x ≤ s₂m) :
    jacobian4D sc op μ₁ μ₂ x 1 1 < 0 ↔ op.D < op.r₁ * μ₂ s₂m := by
  set s := op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x
  have hs_pos : 0 < s := s21_pos_of_isReducedEq_pos h₂ hx hx21
  have hμ : μ₂ s = op.D₁ := by
    have h := congrArg x21R hx.2
    simp only [x21R_am2ReducedField, x21R_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx21.ne')
  rw [jacobian4D_one_one_of_isReducedEq_pos h₂ hx hx21]
  have hiff : -sc.k₃ * deriv μ₂ s * x21R x < 0 ↔ 0 < deriv μ₂ s := by
    rw [mul_assoc, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left sc.k₃_pos,
      mul_pos_iff_of_pos_right hx21]
  have hD_lt : op.D₁ < μ₂ s₂m ↔ op.D < op.r₁ * μ₂ s₂m := by
    rw [SerialOpParams.D₁_def, div_lt_iff₀ op.r₁_pos, mul_comm (μ₂ s₂m) op.r₁]
  rw [hiff, ← hD_lt]
  constructor
  · intro hder
    have hne : s ≠ s₂m := fun heq ↦ hder.ne' (heq ▸ h₂.deriv_peak_eq_zero)
    exact hμ ▸ h₂.lt_peak_of_ne hs_pos.le hne
  · intro hlt
    have hne : s ≠ s₂m := fun heq ↦ hlt.ne (hμ.symm.trans (congrArg μ₂ heq))
    exact h₂.deriv_pos_of_mem_Ioo ⟨hs_pos, lt_of_le_of_ne hs2m hne⟩

private lemma diag3_lt_iff_zero (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx3 : x22R x = 0) (hx2 : 0 ≤ x12R x) :
    jacobian4D sc op μ₁ μ₂ x 3 3 < 0 ↔
      ((op.s2In + sc.k₂ * x12R x : ℝ) : WithTop ℝ) ∉
        Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m) := by
  rw [jacobian4D_three_three_of_eq_zero hx3 hx2, sub_neg, lambda21Two_def, lambda22Two_def]
  exact (notMem_Icc_lambda2_iff_apply_lt h₂
    (add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx2)) op.D₂_pos).symm

private lemma diag3_pos_iff_zero (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx3 : x22R x = 0) (hx2 : 0 ≤ x12R x) :
    0 < jacobian4D sc op μ₁ μ₂ x 3 3 ↔
      lambda21Two op μ₂ s₂m < ((op.s2In + sc.k₂ * x12R x : ℝ) : WithTop ℝ) ∧
        ((op.s2In + sc.k₂ * x12R x : ℝ) : WithTop ℝ) < lambda22Two op μ₂ s₂m := by
  rw [jacobian4D_three_three_of_eq_zero hx3 hx2, sub_pos, lambda21Two_def, lambda22Two_def]
  exact lt_apply_iff_btwn_lambda2 h₂
    (add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx2)) op.D₂_pos

private lemma diag3_lt_iff_pos_zero (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx21 : x21R x = 0) (hx22 : 0 < x22R x)
    (hs2m : op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x ≤ s₂m) :
    jacobian4D sc op μ₁ μ₂ x 3 3 < 0 ↔ op.D < op.r₂ * μ₂ s₂m := by
  set s := op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x
  have hs_pos : 0 < s := s22_pos_of_isReducedEq_pos h₁ h₂ hx hx22
  have hμ : μ₂ s = op.D₂ := by
    have h := congrArg x22R hx.2
    simp only [x22R_am2ReducedField, hx21, zero_sub, x22R_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hx22.ne')
  rw [jacobian4D_three_three_of_isReducedEq_pos h₁ h₂ hx hx22, hμ, sub_self, zero_sub]
  change -(sc.k₃ * deriv μ₂ s * x22R x) < 0 ↔ op.D < op.r₂ * μ₂ s₂m
  have hiff : -(sc.k₃ * deriv μ₂ s * x22R x) < 0 ↔ 0 < deriv μ₂ s := by
    rw [neg_lt_zero, mul_pos_iff_of_pos_right hx22, mul_pos_iff_of_pos_left sc.k₃_pos]
  have hD_lt : op.D₂ < μ₂ s₂m ↔ op.D < op.r₂ * μ₂ s₂m := by
    rw [SerialOpParams.D₂_def, div_lt_iff₀ op.r₂_pos, mul_comm (μ₂ s₂m) op.r₂]
  rw [hiff, ← hD_lt]
  constructor
  · intro hder
    have hne : s ≠ s₂m := fun heq ↦ hder.ne' (heq ▸ h₂.deriv_peak_eq_zero)
    exact hμ ▸ h₂.lt_peak_of_ne hs_pos.le hne
  · intro hlt
    have hne : s ≠ s₂m := fun heq ↦ hlt.ne (hμ.symm.trans (congrArg μ₂ heq))
    exact h₂.deriv_pos_of_mem_Ioo ⟨hs_pos, lt_of_le_of_ne hs2m hne⟩

end DiagHelpers

/-! ## 2. Stability of `\mathcal{E}_{10}^{10}` and `\mathcal{E}_{10}^{11}` -/

section E10Stability

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

/-- Equivalence between `\phi_1 < 0 \lor \phi_2 > 0` (in `WithBot ℝ`) and
`S_2^{in} + k_2 X_1^{2*} \notin [\lambda_2^{21}, \lambda_2^{22}]`. -/
theorem phi1_lt_zero_or_zero_lt_phi2_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) :
    (phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ∨
        (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) ↔
      ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) ∉
        Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m) := by
  rw [phi1_lt_zero_iff, zero_lt_phi2_iff, mem_Icc, not_and_or, not_le, not_le]

/-- Algebraic equivalence rewriting the upper-chemostat condition for `\mathcal{E}_{10}^{10}`
and `\mathcal{E}_{10}^{11}` in terms of `F_{11}` and `F_{12}`. -/
theorem e10_10_upper_cond_iff (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ↔
      op.r₁ * μ₂ s₂m < op.D ∨
        ((op.s1In : WithTop ℝ) < F11 sc op μ₁ μ₂ m₁ s₂m ∨
          F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)) := by
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl11)
  have hnn : 0 ≤ op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) := by
    have hlt : s₁ < op.s1In := by rw [← WithTop.coe_lt_coe, hs₁]; exact hl11
    rw [← hs₁, WithTop.untopD_coe]
    have := div_pos sc.k₂_pos sc.k₁_pos
    nlinarith [op.s2In_nonneg]
  rw [lambda21One_def, lambda22One_def, notMem_Icc_lambda2_iff_apply_lt h₂ hnn op.D₁_pos,
    apply_lt_iff_not_mem_lambda2 h₂ hnn op.D₁_pos, ← lambda21One_def, ← lambda22One_def]
  by_cases hD : op.r₁ * μ₂ s₂m < op.D
  · refine ⟨fun _ ↦ Or.inl hD, fun _ ↦ Or.inl ?_⟩
    rw [(lambda21One_eq_top_iff op h₂).mpr hD]
    exact WithTop.coe_lt_top _
  · have hle : op.D ≤ op.r₁ * μ₂ s₂m := not_lt.mp hD
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((lambda21One_ne_top_iff op h₂).mpr hle)
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((lambda22One_ne_top_iff op h₂).mpr hle)
    rw [F11_def, F12_def, ← hs₁, ← ha, ← hb, Fcurve_coe_coe, Fcurve_coe_coe,
      WithTop.untopD_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
      WithTop.coe_lt_coe]
    have hk : 0 < sc.k₁ / sc.k₂ := div_pos sc.k₁_pos sc.k₂_pos
    have hiff1 : op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁) < a ↔
        op.s1In < s₁ + (sc.k₁ / sc.k₂) * (a - op.s2In) := by
      rw [← sub_pos, ← mul_pos_iff_of_pos_left hk]
      have heq : (sc.k₁ / sc.k₂) * (a - (op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁))) =
          s₁ + (sc.k₁ / sc.k₂) * (a - op.s2In) - op.s1In := by
        field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]; ring
      rw [heq, sub_pos]
    have hiff2 : b < op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁) ↔
        s₁ + (sc.k₁ / sc.k₂) * (b - op.s2In) < op.s1In := by
      rw [← sub_pos, ← mul_pos_iff_of_pos_left hk]
      have heq : (sc.k₁ / sc.k₂) * (op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁) - b) =
          op.s1In - (s₁ + (sc.k₁ / sc.k₂) * (b - op.s2In)) := by
        field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]; ring
      rw [heq, sub_pos]
    rw [hiff1, hiff2]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hD⟩

/-- Exact Hurwitz equivalence for `\mathcal{E}_{10}^{10}`. -/
theorem isHurwitzStable_jacobian4D_E10_10_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    (jacobian4D sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁)).IsHurwitzStable ↔
      ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      (phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ∨
        (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) := by
  have hE := (isReducedEq_eqE10_10_iff (sc := sc) (op := op) h₁ h₂).mpr hl11
  have ha11 := diag0_neg_of_pos h₁ hE.1 hE.2.1
  have ha33 := jacobian4D_two_two_neg_of_isReducedEq_pos h₁ hE.1 hE.2.2
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) 3 3 < 0) ↔ _
  rw [diag1_lt_iff_zero h₂ rfl hE.2.1.le, diag3_lt_iff_zero h₂ rfl hE.2.2.le]
  have heq : op.s2In + sc.k₂ * x11R (eqE10_10 sc op μ₁ m₁) =
      op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) := by
    simp only [x11R_eqE10_10]; ring
  rw [heq, x12R_eqE10_10, ← phi1_lt_zero_or_zero_lt_phi2_iff]
  exact ⟨fun ⟨_, b, _, d⟩ ↦ ⟨b, d⟩, fun ⟨b, d⟩ ↦ ⟨ha11, b, ha33, d⟩⟩

/-- Local exponential and asymptotic stability of `\mathcal{E}_{10}^{10}` and
`\mathcal{F}_{10}^{10}`. -/
theorem isLES_E10_10_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hs21 : ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
      WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m))
    (hphi : phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ∨
      (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) :
    IsBranchLES sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) :=
  isLES_of_diag_neg sc op h₁ h₂
    ((isReducedEq_eqE10_10_iff (sc := sc) (op := op) h₁ h₂).mpr hl11).1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E10_10_iff h₁ h₂ hl11).mpr ⟨hs21, hphi⟩))

/-- Nonlinear instability of `\mathcal{E}_{10}^{10}` and `\mathcal{F}_{10}^{10}` on the strict
complement. -/
theorem unstable_E10_10_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (h : (lambda21One op μ₂ s₂m <
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∧
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) < lambda22One op μ₂ s₂m) ∨
      ((0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧
        phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ))) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁) := by
  have hE := (isReducedEq_eqE10_10_iff (sc := sc) (op := op) h₁ h₂).mpr hl11
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ?_
  rcases h with hs21 | ⟨hp1, hp2⟩
  · refine ⟨1, (diag1_pos_iff_zero h₂ rfl hE.2.1.le).mpr ?_⟩
    have heq : op.s2In + sc.k₂ * x11R (eqE10_10 sc op μ₁ m₁) =
        op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) := by
      simp only [x11R_eqE10_10]; ring
    rwa [heq]
  · refine ⟨3, (diag3_pos_iff_zero h₂ rfl hE.2.2.le).mpr ?_⟩
    rw [x12R_eqE10_10]
    exact ⟨(zero_lt_phi1_iff sc op μ₁ μ₂ m₁ s₂m).mp hp1,
      (phi2_lt_zero_iff sc op μ₁ μ₂ m₁ s₂m).mp hp2⟩

/-- Exact Hurwitz equivalence for `\mathcal{E}_{10}^{11}` (`\label{TableCondStab}`, including
`D < D_2^m`). -/
theorem isHurwitzStable_jacobian4D_E10_11_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) :
    (jacobian4D sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ↔
      ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      op.D < op.r₂ * μ₂ s₂m := by
  have hE := (isReducedEq_eqE10_11_iff (sc := sc) (op := op) h₁ h₂).mpr ⟨hl11, hphi⟩
  have ha11 := diag0_neg_of_pos h₁ hE.1 hE.2.1
  have ha33 := jacobian4D_two_two_neg_of_isReducedEq_pos h₁ hE.1 hE.2.2.1
  have hl21 := (zero_lt_phi1_iff sc op μ₁ μ₂ m₁ s₂m).mp hphi
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21)
  obtain ⟨⟨_, hs_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21Two_def op μ₂ s₂m ▸ hs.symm)
  have hphi_eq := (phiAux_pos_formula (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁)
    (l2 := lambda21Two op μ₂ s₂m) (phi1_def sc op μ₁ μ₂ m₁ s₂m ▸ hphi)).2.1
  rw [← phi1_def, ← hs, WithTop.untopD_coe] at hphi_eq
  have hs2m : op.s2In + sc.k₂ * x12R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ≤ s₂m := by
    simp only [x12R_eqE10_11, x22R_eqE10_11, hphi_eq, mul_div_cancel₀ _ sc.k₃_ne_zero]
    linarith
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) 3 3 < 0) ↔ _
  rw [diag1_lt_iff_zero h₂ rfl hE.2.1.le,
    diag3_lt_iff_pos_zero h₁ h₂ hE.1 rfl hE.2.2.2 hs2m]
  have heq : op.s2In + sc.k₂ * x11R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) =
      op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) := by
    simp only [x11R_eqE10_11]; ring
  rw [heq]
  exact ⟨fun ⟨_, b, _, d⟩ ↦ ⟨b, d⟩, fun ⟨b, d⟩ ↦ ⟨ha11, b, ha33, d⟩⟩

/-- Local exponential and asymptotic stability of `\mathcal{E}_{10}^{11}` and
`\mathcal{F}_{10}^{11}`. -/
theorem isLES_E10_11_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) (hD : op.D < op.r₂ * μ₂ s₂m)
    (hs21 : ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
      WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m)) :
    IsBranchLES sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) :=
  isLES_of_diag_neg sc op h₁ h₂
    ((isReducedEq_eqE10_11_iff (sc := sc) (op := op) h₁ h₂).mpr ⟨hl11, hphi⟩).1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E10_11_iff h₁ h₂ hl11 hphi).mpr ⟨hs21, hD⟩))

/-- Nonlinear instability of `\mathcal{E}_{10}^{11}` and `\mathcal{F}_{10}^{11}` on the strict
complement. -/
theorem unstable_E10_11_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m)
    (hs21 : lambda21One op μ₂ s₂m <
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∧
      ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) < lambda22One op μ₂ s₂m) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) := by
  have hE := (isReducedEq_eqE10_11_iff (sc := sc) (op := op) h₁ h₂).mpr ⟨hl11, hphi⟩
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ⟨1, (diag1_pos_iff_zero h₂ rfl hE.2.1.le).mpr ?_⟩
  have heq : op.s2In + sc.k₂ * x11R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) =
      op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) := by
    simp only [x11R_eqE10_11]; ring
  rwa [heq]

end E10Stability

/-! ## 3. Stability of `\mathcal{E}_{01}^{01}`, `\mathcal{E}_{01}^{11}`, `\mathcal{E}_{11}^{11}` -/

section E01E11Stability

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma jacobian4D_three_three_neg_E01_01 (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    jacobian4D sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) 3 3 < 0 := by
  have hE := (isReducedEq_eqE01_01_iff (sc := sc) (op := op) h₁ h₂).mpr hl21
  have hxm : x1m sc op s₂m ≤ (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21)
    obtain ⟨⟨_, hs_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21One_def op μ₂ s₂m ▸ hs.symm)
    rw [x1m_def, ← hs, WithTop.untopD_coe]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hs_le op.s2In) sc.k₃_nonneg
  have hder := lemH2_deriv_lt_at_unique (sc := sc) h₂ hE.2.1 hxm
    (x22E01_01_mem_Ioo h₂ hl21)
  rw [jacobian4D_three_three_eq_mul_sub_deriv_f2 h₁ h₂ hE.1 rfl hE.2.2]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hder) hE.2.2

/-- Exact Hurwitz equivalence for `\mathcal{E}_{01}^{01}` (`\label{TableCondStab}`, including
`D < D_1^m`). -/
theorem isHurwitzStable_jacobian4D_E01_01_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    (jacobian4D sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m)).IsHurwitzStable ↔
      (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) ∧
      op.D < op.r₁ * μ₂ s₂m := by
  have hE := (isReducedEq_eqE01_01_iff (sc := sc) (op := op) h₁ h₂).mpr hl21
  have ha44 := jacobian4D_three_three_neg_E01_01 (sc := sc) h₁ h₂ hl21
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21)
  obtain ⟨⟨_, hs_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21One_def op μ₂ s₂m ▸ hs.symm)
  have hs2m : op.s2In + sc.k₂ * x11R (eqE01_01 sc op μ₂ s₂m) -
      sc.k₃ * x21R (eqE01_01 sc op μ₂ s₂m) ≤ s₂m := by
    simpa [x11R_eqE01_01, x21R_eqE01_01, ← hs, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs_le
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) 3 3 < 0) ↔ _
  rw [diag0_lt_iff_zero h₁ rfl, diag2_lt_iff_zero h₁ rfl,
    diag1_lt_iff_pos h₂ hE.1 hE.2.1 hs2m, lt_min_iff]
  exact ⟨fun ⟨a, b, c, _⟩ ↦ ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ ↦ ⟨a, b, c, ha44⟩⟩

/-- Local exponential and asymptotic stability of `\mathcal{E}_{01}^{01}` and
`\mathcal{F}_{01}^{01}`. -/
theorem isLES_E01_01_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) (hD : op.D < op.r₁ * μ₂ s₂m)
    (hs1 : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁)) :
    IsBranchLES sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) :=
  isLES_of_diag_neg sc op h₁ h₂
    ((isReducedEq_eqE01_01_iff (sc := sc) (op := op) h₁ h₂).mpr hl21).1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E01_01_iff h₁ h₂ hl21).mpr ⟨hs1, hD⟩))

/-- Nonlinear instability of `\mathcal{E}_{01}^{01}` and `\mathcal{F}_{01}^{01}` on the strict
complement. -/
theorem unstable_E01_01_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hs1 : min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) < (op.s1In : WithTop ℝ)) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m) := by
  have hE := (isReducedEq_eqE01_01_iff (sc := sc) (op := op) h₁ h₂).mpr hl21
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ?_
  rcases min_lt_iff.mp hs1 with h1 | h2
  · exact ⟨0, (diag0_pos_iff_zero h₁ rfl).mpr h1⟩
  · exact ⟨2, (diag2_pos_iff_zero h₁ rfl).mpr h2⟩

/-- Exact Hurwitz equivalence for any `\mathcal{E}_{01}^{11}` branch at `x22`
(`\label{TableCondStab}`, including `D < D_1^m`). -/
theorem isHurwitzStable_jacobian4D_E01_11At_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) :
    (jacobian4D sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ↔
      (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧
      op.D < op.r₁ * μ₂ s₂m ∧
      deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 <
        deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22 := by
  have hchar := (isReducedEq_eqE01_11At_iff (sc := sc) (op := op) h₁ h₂).mp hE
  have ha33 := jacobian4D_two_two_neg_of_isReducedEq_pos h₁ hE.1 hE.2.2.1
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hchar.2.1)
  obtain ⟨⟨_, hs_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21One_def op μ₂ s₂m ▸ hs.symm)
  have hs2m : op.s2In + sc.k₂ * x11R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) -
      sc.k₃ * x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ≤ s₂m := by
    simpa [x11R_eqE01_11At, x21R_eqE01_11At, ← hs, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs_le
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) 3 3 < 0) ↔ _
  rw [diag0_lt_iff_zero h₁ rfl, diag1_lt_iff_pos h₂ hE.1 hE.2.1 hs2m,
    jacobian4D_three_three_lt_zero_iff h₁ h₂ hE.1 hE.2.2.2]
  simp only [x12R_eqE01_11At, x21R_eqE01_11At, x22R_eqE01_11At]
  exact ⟨fun ⟨a, b, _, d⟩ ↦ ⟨a, b, d⟩, fun ⟨a, b, d⟩ ↦ ⟨a, b, ha33, d⟩⟩

/-- Local exponential and asymptotic stability of `\mathcal{E}_{01}^{11}` and
`\mathcal{F}_{01}^{11}`. -/
theorem isLES_E01_11At_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22)
    (hs1 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁) (hD : op.D < op.r₁ * μ₂ s₂m)
    (hder : deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 <
      deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    IsBranchLES sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) :=
  isLES_of_diag_neg sc op h₁ h₂ hE.1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E01_11At_iff h₁ h₂ hE).mpr ⟨hs1, hD, hder⟩))

/-- Automatic local stability of the unique `\mathcal{E}_{01}^{11}` and `\mathcal{F}_{01}^{11}`
equilibrium when `x_2^m ≤ X_2^{1*}` (`S_1^{in} < \lambda_1^1`, `D < D_1^m`). -/
theorem isLES_E01_11At_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22)
    (hs1 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁) (hD : op.D < op.r₁ * μ₂ s₂m)
    (hxm : x2m sc op s₂m ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) ≤
      (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) :
    IsBranchLES sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) := by
  have hchar := (isReducedEq_eqE01_11At_iff (sc := sc) (op := op) h₁ h₂).mp hE
  exact isLES_E01_11At_of_cond h₁ h₂ hE hs1 hD
    (lemH3_deriv_lt_at_unique (sc := sc) h₂ hE.2.1 hxm hchar.2.2.1)

/-- Nonlinear instability of `\mathcal{E}_{01}^{11}` and `\mathcal{F}_{01}^{11}` on the strict
complement. -/
theorem unstable_E01_11At_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22)
    (h : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∨
      deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22 <
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) := by
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ?_
  rcases h with hs1 | hder
  · exact ⟨0, (diag0_pos_iff_zero h₁ rfl).mpr hs1⟩
  · refine ⟨3, ?_⟩
    rw [jacobian4D_three_three_eq_mul_sub_deriv h₁ h₂ hE.1 hE.2.2.2]
    simp only [x12R_eqE01_11At, x21R_eqE01_11At, x22R_eqE01_11At]
    exact mul_pos (sub_pos.mpr hder) hE.2.2.2

/-- Exact Hurwitz equivalence for any `\mathcal{E}_{11}^{11}` branch at `x22`
(`\label{TableCondStab}`, including `D < D_1^m`). -/
theorem isHurwitzStable_jacobian4D_E11_11At_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) :
    (jacobian4D sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ↔
      op.D < op.r₁ * μ₂ s₂m ∧
      deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 <
        deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22 := by
  have hchar := (isReducedEq_eqE11_11At_iff (sc := sc) (op := op) h₁ h₂).mp hE
  have ha11 := diag0_neg_of_pos h₁ hE.1 hE.2.1
  have ha33 := jacobian4D_two_two_neg_of_isReducedEq_pos h₁ hE.1 hE.2.2.2.1
  have hF := (max_lt_iff.mp hchar.1).2
  rw [F11_def] at hF
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF)
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  obtain ⟨⟨_, hs₂_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21One_def op μ₂ s₂m ▸ hs₂.symm)
  obtain ⟨l₁, hl₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  have hs2m : op.s2In + sc.k₂ * x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) -
      sc.k₃ * x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ≤ s₂m := by
    have heq : op.s2In + sc.k₂ * x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) -
        sc.k₃ * x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) = s₂ := by
      simp only [x11R_eqE11_11At, x21R_eqE11_11At, F11_def, ← hl₁, ← hs₂, Fcurve_coe_coe,
        WithTop.untopD_coe]
      field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring
    exact heq ▸ hs₂_le
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) 3 3 < 0) ↔ _
  rw [diag1_lt_iff_pos h₂ hE.1 hE.2.2.1 hs2m,
    jacobian4D_three_three_lt_zero_iff h₁ h₂ hE.1 hE.2.2.2.2]
  simp only [x12R_eqE11_11At, x21R_eqE11_11At, x22R_eqE11_11At]
  exact ⟨fun ⟨_, b, _, d⟩ ↦ ⟨b, d⟩, fun ⟨b, d⟩ ↦ ⟨ha11, b, ha33, d⟩⟩

/-- Local exponential and asymptotic stability of `\mathcal{E}_{11}^{11}` and
`\mathcal{F}_{11}^{11}`. -/
theorem isLES_E11_11At_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22)
    (hD : op.D < op.r₁ * μ₂ s₂m)
    (hder : deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 <
      deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22) :
    IsBranchLES sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) :=
  isLES_of_diag_neg sc op h₁ h₂ hE.1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E11_11At_iff h₁ h₂ hE).mpr ⟨hD, hder⟩))

/-- Automatic local stability of the unique `\mathcal{E}_{11}^{11}` and `\mathcal{F}_{11}^{11}`
equilibrium when `x_2^m ≤ X_2^{1*}` (`D < D_1^m`). -/
theorem isLES_E11_11At_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22)
    (hD : op.D < op.r₁ * μ₂ s₂m)
    (hxm : x2m sc op s₂m (x12SolE10 sc op μ₁ m₁) ≤
      x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) :
    IsBranchLES sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) := by
  have hchar := (isReducedEq_eqE11_11At_iff (sc := sc) (op := op) h₁ h₂).mp hE
  exact isLES_E11_11At_of_cond h₁ h₂ hE hD
    (lemH3_deriv_lt_at_unique (sc := sc) h₂ hE.2.2.1 hxm
      (by simpa [x21R_eqE11_11At] using hchar.2.1))

/-- Nonlinear instability of `\mathcal{E}_{11}^{11}` and `\mathcal{F}_{11}^{11}` on the strict
complement. -/
theorem unstable_E11_11At_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22)
    (hder : deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22 <
      deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) := by
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ⟨3, ?_⟩
  rw [jacobian4D_three_three_eq_mul_sub_deriv h₁ h₂ hE.1 hE.2.2.2.2]
  simp only [x12R_eqE11_11At, x21R_eqE11_11At, x22R_eqE11_11At] at hder ⊢
  exact mul_pos (sub_pos.mpr hder) hE.2.2.2.2

end E01E11Stability

/-! ## 4. Combined `\label{propstab}` / `\label{TableCondStab}` Theorem -/

/-- **Proposition `\label{propstab}` & `\label{TableCondStab}`**: complete local stability and
instability summary across all 15 steady-state families (4D reduced and 8D cascade/serial):
(1) the six families `\mathcal{E}_{00}^{02}`, `\mathcal{E}_{00}^{12}`,
`\mathcal{E}_{10}^{12}`, `\mathcal{E}_{02}^{01}`, `\mathcal{E}_{02}^{11}`, and
`\mathcal{E}_{12}^{11}` are unconditionally non-Hurwitz and nonlinearly Lyapunov unstable
whenever they exist; (2) for every other steady state `x`, `(cascadeJacobian8D ... x)` is
Hurwitz stable iff `(jacobian4D ... x)` is Hurwitz stable, and whenever all four reduced diagonal
entries are negative `IsBranchLES` holds (with exact Hurwitz characterizations for all nine
stabilizable families). -/
theorem propstab_tableCondStab (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m)) ∧
    (max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m)) ∧
    (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) → (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m →
      IsBranchUnstable sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m)) ∧
    (∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
        0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22)) ∧
    (∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22)) ∧
    (∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      IsBranchUnstable sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22)) ∧
    (∀ x : State4, IsReducedEq sc op μ₁ μ₂ x →
      ((cascadeJacobian8D sc op μ₁ μ₂ x).IsHurwitzStable ↔
        (jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable) ∧
      ((jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable → IsBranchLES sc op μ₁ μ₂ x)) ∧
    ((jacobian4D sc op μ₁ μ₂ eqE00_00).IsHurwitzStable ↔
      (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m)) ∧
    (lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) →
      ((jacobian4D sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m)).IsHurwitzStable ↔
        (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) ∧
        (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
        op.D < op.r₂ * μ₂ s₂m)) ∧
    (lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) →
      ((jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁)).IsHurwitzStable ↔
        (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧
        (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m))) ∧
    (max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ) →
      ((jacobian4D sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ↔
        (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧
        (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
        op.D < op.r₂ * μ₂ s₂m)) ∧
    (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) →
      ((jacobian4D sc op μ₁ μ₂ (eqE10_10 sc op μ₁ m₁)).IsHurwitzStable ↔
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
        (phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ∨
          (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m))) ∧
    (lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) → (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m →
      ((jacobian4D sc op μ₁ μ₂ (eqE10_11 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ↔
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1One op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
        op.D < op.r₂ * μ₂ s₂m)) ∧
    (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) →
      ((jacobian4D sc op μ₁ μ₂ (eqE01_01 sc op μ₂ s₂m)).IsHurwitzStable ↔
        (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) ∧
        op.D < op.r₁ * μ₂ s₂m)) ∧
    (∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      ((jacobian4D sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ↔
        (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧
        op.D < op.r₁ * μ₂ s₂m ∧
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 <
          deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22)) ∧
    (∀ x22 : ℝ, (IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) →
      ((jacobian4D sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ↔
        op.D < op.r₁ * μ₂ s₂m ∧
        deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 <
          deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22)) :=
  ⟨fun h ↦ (unstable_E00_02 h₁ h₂ h).2.2,
   fun h ↦ (unstable_E00_12 h₁ h₂ h).2.2,
   fun hl hp ↦ (unstable_E10_12 h₁ h₂ hl hp).2.2,
   fun _ hE ↦ (unstable_E02_01 h₁ h₂ hE).2.2,
   fun _ hE ↦ (unstable_E02_11 h₁ h₂ hE).2.2,
   fun _ hE ↦ (unstable_E12_11 h₁ h₂ hE).2.2,
   fun x hx ↦ ⟨cascadeJacobian8D_isHurwitzStable_iff sc op μ₁ μ₂ x, fun hhur ↦
     isLES_of_diag_neg sc op h₁ h₂ hx
       ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ x).mp hhur)⟩,
   isHurwitzStable_jacobian4D_E00_00_iff h₁ h₂,
   isHurwitzStable_jacobian4D_E00_01_iff h₁ h₂,
   isHurwitzStable_jacobian4D_E00_10_iff h₁ h₂,
   isHurwitzStable_jacobian4D_E00_11_iff h₁ h₂,
   isHurwitzStable_jacobian4D_E10_10_iff h₁ h₂,
   isHurwitzStable_jacobian4D_E10_11_iff h₁ h₂,
   isHurwitzStable_jacobian4D_E01_01_iff h₁ h₂,
   fun _ hE ↦ isHurwitzStable_jacobian4D_E01_11At_iff h₁ h₂ hE,
   fun _ hE ↦ isHurwitzStable_jacobian4D_E11_11At_iff h₁ h₂ hE⟩

end Papers.arxiv_2408_04984
