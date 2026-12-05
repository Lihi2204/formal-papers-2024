module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2412_00585.Basic

import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Primal-Dual Cutting-Plane Scheme for `arxiv-2412.00585`

Formalizes the generic bundle management subroutine (GBM), the primal-dual cutting-plane (PDCP)
method, its primal-dual gap certificate, bundle quadratic growth, and convergence / iteration
complexity analysis for proximal subproblems in `arXiv:2412.00585`.

## Main declarations

* `Papers.arxiv_2412_00585.IsGbmStep`: one step of Generic Bundle Management.
* `Papers.arxiv_2412_00585.pdcpModelVal`, `Papers.arxiv_2412_00585.pdcpGap`: bundle model
  minimum value `m_j` and primal-dual cutting-plane gap `t_j`.
* `Papers.arxiv_2412_00585.IsPdcpRun`: execution trace of Algorithm PDCP,
  plus verification of both explicit auxiliary iterate rules (`tx_convexComb_satisfies_ineq`,
  `tx_argmin_satisfies_ineq`).
* `Papers.arxiv_2412_00585.pdcp_primalDualGap_le`,
  `Papers.arxiv_2412_00585.toReal_pdcp_primalDualGap_le`: primal-dual gap certificate
  `\phi^\lambda(\tilde x_j) + f^*(s_j) + (h^\lambda)^*(-s_j) ≤ t_j`.
* `Papers.arxiv_2412_00585.gbm_quad_growth`: quadratic growth for the aggregated bundle model
  `\bar \Gamma_j`.
* `Papers.arxiv_2412_00585.pdcpGap_one_le`, `Papers.arxiv_2412_00585.pdcp_step_recurrence`,
  `Papers.arxiv_2412_00585.pdcp_triWeight_mul_gap_le`, `Papers.arxiv_2412_00585.pdcp_gap_le`,
  `Papers.arxiv_2412_00585.pdcp_iteration_complexity`,
  `Papers.arxiv_2412_00585.exists_pdcp_iteration_complexity`: gap decay and iteration complexity.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`):
`\label{alg:GBM}`,
`\label{ineq:tj}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_00585

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

section NormedSpaceDefs

variable {H : Type*} [NormedAddCommGroup H]

private lemma proxObjective_ne_top {f h : H → EReal} {u : H}
    (hf_bot : f u ≠ ⊥) (hf_top : f u ≠ ⊤) (hh_bot : h u ≠ ⊥) (hh_top : h u ≠ ⊤)
    (lam : ℝ) (x₀ : H) : proxObjective f h lam x₀ u ≠ ⊤ := by
  rw [proxObjective_def, ereal_add_ne_top_iff hf_bot (proxRegularizer_ne_bot hh_bot lam x₀)]
  exact ⟨hf_top, (proxRegularizer_ne_top_iff hh_bot lam x₀).mpr hh_top⟩

private lemma toReal_proxObjective_eq_add {f h : H → EReal} {u : H}
    (hf_bot : f u ≠ ⊥) (hf_top : f u ≠ ⊤) (hh_bot : h u ≠ ⊥) (hh_top : h u ≠ ⊤)
    (lam : ℝ) (x₀ : H) :
    (proxObjective f h lam x₀ u).toReal = (f u).toReal + (proxRegularizer h lam x₀ u).toReal := by
  rw [proxObjective_def,
    EReal.toReal_add hf_top hf_bot ((proxRegularizer_ne_top_iff hh_bot lam x₀).mpr hh_top)
      (proxRegularizer_ne_bot hh_bot lam x₀)]

/-! ### Model value and primal-dual gap (`eq:mj`) -/

/-- Bundle model objective value `\Gamma(x) + h^\lambda(x)` (eq. `eq:mj`). -/
def pdcpModelVal (Γ h : H → EReal) (lam : ℝ) (x₀ x : H) : EReal :=
  Γ x + proxRegularizer h lam x₀ x

/-- Defining formula for `pdcpModelVal`. -/
theorem pdcpModelVal_def (Γ h : H → EReal) (lam : ℝ) (x₀ x : H) :
    pdcpModelVal Γ h lam x₀ x = Γ x + proxRegularizer h lam x₀ x := by rfl

theorem pdcpModelVal_ne_bot {Γ h : H → EReal} {lam : ℝ} {x₀ x : H}
    (hΓ : Γ x ≠ ⊥) (hh : h x ≠ ⊥) : pdcpModelVal Γ h lam x₀ x ≠ ⊥ := by
  rw [pdcpModelVal_def]
  exact EReal.add_ne_bot_iff.mpr ⟨hΓ, proxRegularizer_ne_bot hh lam x₀⟩

theorem pdcpModelVal_ne_top_iff {Γ h : H → EReal} {lam : ℝ} {x₀ x : H}
    (hΓ : Γ x ≠ ⊥) (hh : h x ≠ ⊥) :
    pdcpModelVal Γ h lam x₀ x ≠ ⊤ ↔ Γ x ≠ ⊤ ∧ h x ≠ ⊤ := by
  rw [pdcpModelVal_def, ereal_add_ne_top_iff hΓ (proxRegularizer_ne_bot hh lam x₀),
    proxRegularizer_ne_top_iff hh lam x₀]

theorem toReal_pdcpModelVal {Γ h : H → EReal} {lam : ℝ} {x₀ x : H}
    (hΓ_bot : Γ x ≠ ⊥) (hΓ_top : Γ x ≠ ⊤) (hh_bot : h x ≠ ⊥) (hh_top : h x ≠ ⊤) :
    (pdcpModelVal Γ h lam x₀ x).toReal = (Γ x).toReal + (proxRegularizer h lam x₀ x).toReal := by
  rw [pdcpModelVal_def,
    EReal.toReal_add hΓ_top hΓ_bot ((proxRegularizer_ne_top_iff hh_bot lam x₀).mpr hh_top)
      (proxRegularizer_ne_bot hh_bot lam x₀)]

/-- Primal-dual cutting-plane gap `t = \phi^\lambda(\tilde x) - m` (eq. `eq:mj`). -/
def pdcpGap (f h : H → EReal) (lam : ℝ) (x₀ : H) (Γ : H → EReal) (x tx : H) : ℝ :=
  (proxObjective f h lam x₀ tx).toReal - (pdcpModelVal Γ h lam x₀ x).toReal

/-- Defining formula for `pdcpGap`. -/
theorem pdcpGap_def (f h : H → EReal) (lam : ℝ) (x₀ : H) (Γ : H → EReal) (x tx : H) :
    pdcpGap f h lam x₀ Γ x tx =
      (proxObjective f h lam x₀ tx).toReal - (pdcpModelVal Γ h lam x₀ x).toReal := by rfl

/-- Nonnegativity of the cutting-plane gap when `\Gamma ≤ f` and `x` minimizes `\Gamma + h^\lambda`.
-/
theorem pdcpGap_nonneg {f h Γ : H → EReal} {lam : ℝ} {x₀ x tx : H}
    (hΓ_bot : Γ x ≠ ⊥) (hh_bot_x : h x ≠ ⊥) (hf_bot_tx : f tx ≠ ⊥) (hh_bot_tx : h tx ≠ ⊥)
    (hf_top : f tx ≠ ⊤) (hh_top : h tx ≠ ⊤) (hΓ_le : ∀ u, Γ u ≤ f u)
    (hmin : ∀ u, pdcpModelVal Γ h lam x₀ x ≤ pdcpModelVal Γ h lam x₀ u) :
    0 ≤ pdcpGap f h lam x₀ Γ x tx := by
  rw [pdcpGap_def, sub_nonneg]
  have hle : pdcpModelVal Γ h lam x₀ x ≤ proxObjective f h lam x₀ tx := by
    calc pdcpModelVal Γ h lam x₀ x
        ≤ pdcpModelVal Γ h lam x₀ tx := hmin tx
      _ = Γ tx + proxRegularizer h lam x₀ tx := pdcpModelVal_def _ _ _ _ _
      _ ≤ f tx + proxRegularizer h lam x₀ tx := add_le_add (hΓ_le tx) le_rfl
      _ = proxObjective f h lam x₀ tx := (proxObjective_def _ _ _ _ _).symm
  exact EReal.toReal_le_toReal hle (pdcpModelVal_ne_bot hΓ_bot hh_bot_x)
    (proxObjective_ne_top hf_bot_tx hf_top hh_bot_tx hh_top lam x₀)

end NormedSpaceDefs

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Generic Bundle Management (`alg:GBM`) -/

/-- One step of Generic Bundle Management (`alg:GBM`, eqs. `def:Gammaj` and `def:bar Gamma`):
given a current model `\Gamma_j ≤ f`, produces `\Gamma_{j+1} ≤ f` majorizing a convex combination
of an aggregated model `\bar \Gamma_j` and the linearization `\ell_f(\cdot; x_j)`. -/
def IsGbmStep (f h : H → EReal) (f' : H → H) (lam tau : ℝ) (x₀ x_j : H)
    (Γ_j Γ_next : H → EReal) : Prop :=
  0 < lam ∧ tau ∈ Icc (0 : ℝ) 1 ∧ IsClosedConvex Γ_j ∧ (∀ u, Γ_j u ≤ f u) ∧
    IsClosedConvex Γ_next ∧ (∀ u, Γ_next u ≤ f u) ∧
    ∃ Γbar : H → EReal, IsClosedConvex Γbar ∧ (∀ u, Γbar u ≤ f u) ∧
      Γbar x_j = Γ_j x_j ∧
      (∀ u, Γbar x_j + proxRegularizer h lam x₀ x_j ≤ Γbar u + proxRegularizer h lam x₀ u) ∧
      ∀ u, (tau : EReal) * Γbar u +
        ((1 - tau : ℝ) : EReal) * erealLinearization f f' x_j u ≤ Γ_next u

/-- Defining formula for `IsGbmStep`. -/
theorem isGbmStep_def (f h : H → EReal) (f' : H → H) (lam tau : ℝ) (x₀ x_j : H)
    (Γ_j Γ_next : H → EReal) :
    IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next =
      (0 < lam ∧ tau ∈ Icc (0 : ℝ) 1 ∧ IsClosedConvex Γ_j ∧ (∀ u, Γ_j u ≤ f u) ∧
        IsClosedConvex Γ_next ∧ (∀ u, Γ_next u ≤ f u) ∧
        ∃ Γbar : H → EReal, IsClosedConvex Γbar ∧ (∀ u, Γbar u ≤ f u) ∧
          Γbar x_j = Γ_j x_j ∧
          (∀ u, Γbar x_j + proxRegularizer h lam x₀ x_j ≤ Γbar u + proxRegularizer h lam x₀ u) ∧
          ∀ u, (tau : EReal) * Γbar u +
            ((1 - tau : ℝ) : EReal) * erealLinearization f f' x_j u ≤ Γ_next u) := by
  rfl

section GbmProjections

variable {f h : H → EReal} {f' : H → H} {lam tau : ℝ} {x₀ x_j : H} {Γ_j Γ_next : H → EReal}

theorem IsGbmStep.lam_pos (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) : 0 < lam :=
  (isGbmStep_def f h f' lam tau x₀ x_j Γ_j Γ_next ▸ hg).1

theorem IsGbmStep.tau_mem_Icc (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) :
    tau ∈ Icc (0 : ℝ) 1 := (isGbmStep_def f h f' lam tau x₀ x_j Γ_j Γ_next ▸ hg).2.1

theorem IsGbmStep.closedConvex_curr (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) :
    IsClosedConvex Γ_j := (isGbmStep_def f h f' lam tau x₀ x_j Γ_j Γ_next ▸ hg).2.2.1

theorem IsGbmStep.le_f_curr (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) (u : H) :
    Γ_j u ≤ f u := (isGbmStep_def f h f' lam tau x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.1 u

theorem IsGbmStep.closedConvex_next (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) :
    IsClosedConvex Γ_next := (isGbmStep_def f h f' lam tau x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.1

theorem IsGbmStep.le_f_next (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) (u : H) :
    Γ_next u ≤ f u := (isGbmStep_def f h f' lam tau x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.2.1 u

theorem IsGbmStep.exists_bar (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) :
    ∃ Γbar : H → EReal, IsClosedConvex Γbar ∧ (∀ u, Γbar u ≤ f u) ∧
      Γbar x_j = Γ_j x_j ∧
      (∀ u, Γbar x_j + proxRegularizer h lam x₀ x_j ≤ Γbar u + proxRegularizer h lam x₀ u) ∧
      ∀ u, (tau : EReal) * Γbar u +
        ((1 - tau : ℝ) : EReal) * erealLinearization f f' x_j u ≤ Γ_next u :=
  (isGbmStep_def f h f' lam tau x₀ x_j Γ_j Γ_next ▸ hg).2.2.2.2.2.2

end GbmProjections

/-! ### Primal-Dual Cutting-Plane Scheme (`alg:PDCP`) -/

/-- Execution trace of the Primal-Dual Cutting-Plane scheme (`alg:PDCP`, eqs. `eq:xj` and
`ineq:txj`). -/
def IsPdcpRun (f h : H → EReal) (f' : H → H) (lam : ℝ) (x₀ : H)
    (tau : ℕ → ℝ) (Γ : ℕ → H → EReal) (x tx s : ℕ → H) : Prop :=
  0 < lam ∧ h x₀ ≠ ⊤ ∧ Γ 1 = erealLinearization f f' x₀ ∧ tx 1 = x 1 ∧
    ∀ j ≥ 1,
      IsClosedConvex (Γ j) ∧ (∀ u, Γ j u ≤ f u) ∧ h (x j) ≠ ⊤ ∧ h (tx j) ≠ ⊤ ∧
      (∀ u, pdcpModelVal (Γ j) h lam x₀ (x j) ≤ pdcpModelVal (Γ j) h lam x₀ u) ∧
      s j ∈ TauCeti.subdifferential (innerₗ H) (Γ j) (x j) ∧
      -s j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) (x j) ∧
      IsGbmStep f h f' lam (tau j) x₀ (x j) (Γ j) (Γ (j + 1)) ∧
      (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
        tau j * (proxObjective f h lam x₀ (tx j)).toReal +
          (1 - tau j) * (proxObjective f h lam x₀ (x (j + 1))).toReal

/-- Defining formula for `IsPdcpRun`. -/
theorem isPdcpRun_def (f h : H → EReal) (f' : H → H) (lam : ℝ) (x₀ : H)
    (tau : ℕ → ℝ) (Γ : ℕ → H → EReal) (x tx s : ℕ → H) :
    IsPdcpRun f h f' lam x₀ tau Γ x tx s =
      (0 < lam ∧ h x₀ ≠ ⊤ ∧ Γ 1 = erealLinearization f f' x₀ ∧ tx 1 = x 1 ∧
        ∀ j ≥ 1,
          IsClosedConvex (Γ j) ∧ (∀ u, Γ j u ≤ f u) ∧ h (x j) ≠ ⊤ ∧ h (tx j) ≠ ⊤ ∧
          (∀ u, pdcpModelVal (Γ j) h lam x₀ (x j) ≤ pdcpModelVal (Γ j) h lam x₀ u) ∧
          s j ∈ TauCeti.subdifferential (innerₗ H) (Γ j) (x j) ∧
          -s j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) (x j) ∧
          IsGbmStep f h f' lam (tau j) x₀ (x j) (Γ j) (Γ (j + 1)) ∧
          (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
            tau j * (proxObjective f h lam x₀ (tx j)).toReal +
              (1 - tau j) * (proxObjective f h lam x₀ (x (j + 1))).toReal) := by rfl

section PdcpProjections

variable {f h : H → EReal} {f' : H → H} {lam : ℝ} {x₀ : H}
variable {tau : ℕ → ℝ} {Γ : ℕ → H → EReal} {x tx s : ℕ → H}

theorem IsPdcpRun.lam_pos (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) : 0 < lam :=
  (isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).1

theorem IsPdcpRun.h_x₀_ne_top (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) : h x₀ ≠ ⊤ :=
  (isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.1

theorem IsPdcpRun.Γ_one (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) :
    Γ 1 = erealLinearization f f' x₀ := (isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.1

theorem IsPdcpRun.tx_one (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) : tx 1 = x 1 :=
  (isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.1

theorem IsPdcpRun.closedConvex_Γ (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ}
    (hj : 1 ≤ j) : IsClosedConvex (Γ j) :=
  ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).1

theorem IsPdcpRun.Γ_le_f (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j)
    (u : H) : Γ j u ≤ f u :=
  ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.1 u

theorem IsPdcpRun.h_x_ne_top (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    h (x j) ≠ ⊤ := ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.2.1

theorem IsPdcpRun.h_tx_ne_top (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    h (tx j) ≠ ⊤ := ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.2.2.1

theorem IsPdcpRun.isMin_x (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j)
    (u : H) : pdcpModelVal (Γ j) h lam x₀ (x j) ≤ pdcpModelVal (Γ j) h lam x₀ u :=
  ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.2.2.2.1 u

theorem IsPdcpRun.s_mem_subdiff_Γ (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ}
    (hj : 1 ≤ j) : s j ∈ TauCeti.subdifferential (innerₗ H) (Γ j) (x j) :=
  ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.2.2.2.2.1

theorem IsPdcpRun.neg_s_mem_subdiff_proxReg (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ}
    (hj : 1 ≤ j) : -s j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) (x j) :=
  ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.2.2.2.2.2.1

theorem IsPdcpRun.gbmStep (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    IsGbmStep f h f' lam (tau j) x₀ (x j) (Γ j) (Γ (j + 1)) :=
  ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.2.2.2.2.2.2.1

theorem IsPdcpRun.tx_ineq (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
      tau j * (proxObjective f h lam x₀ (tx j)).toReal +
        (1 - tau j) * (proxObjective f h lam x₀ (x (j + 1))).toReal :=
  ((isPdcpRun_def f h f' lam x₀ tau Γ x tx s ▸ hr).2.2.2.2 j hj).2.2.2.2.2.2.2.2

/-- Nonnegativity of `t_j` along any PDCP run under the CNCO oracle assumptions. -/
theorem IsPdcpRun.pdcpGap_nonneg {M : ℝ} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ pdcpGap f h lam x₀ (Γ j) (x j) (tx j) :=
  Papers.arxiv_2412_00585.pdcpGap_nonneg ((hr.closedConvex_Γ hj).ne_bot _)
    (ho.closedConvex_h.ne_bot _) (ho.closedConvex_f.ne_bot _) (ho.closedConvex_h.ne_bot _)
    (ho.dom_subset (hr.h_tx_ne_top hj)) (hr.h_tx_ne_top hj) (hr.Γ_le_f hj) (hr.isMin_x hj)

end PdcpProjections

/-- The convex combination choice `\tilde x_{j+1} = \tau_j \tilde x_j + (1 - \tau_j) x_{j+1}`
stays in `\mathrm{dom}\,h` and satisfies the auxiliary iterate inequality (`ineq:txj`). -/
theorem tx_convexComb_satisfies_ineq {f h : H → EReal} {f' : H → H} {M lam : ℝ}
    (ho : IsCncoOracle f h f' M) (hlam : 0 < lam) (x₀ : H)
    {tau : ℝ} (htau : tau ∈ Icc (0 : ℝ) 1) {tx_j x_next : H} (htx : h tx_j ≠ ⊤)
    (hx : h x_next ≠ ⊤) :
    h (tau • tx_j + (1 - tau) • x_next) ≠ ⊤ ∧
      (proxObjective f h lam x₀ (tau • tx_j + (1 - tau) • x_next)).toReal ≤
        tau * (proxObjective f h lam x₀ tx_j).toReal +
          (1 - tau) * (proxObjective f h lam x₀ x_next).toReal := by
  have ha : 0 ≤ tau := htau.1
  have hb : 0 ≤ 1 - tau := by linarith [htau.2]
  have hab : tau + (1 - tau) = 1 := by ring
  refine ⟨ho.closedConvex_h.convex_dom htx hx ha hb hab, ?_⟩
  have hconv := convexOn_toReal_proxObjective ho.closedConvex_f ho.closedConvex_h
    (fun u hu ↦ ho.dom_subset hu) hlam x₀
  simpa [smul_eq_mul] using hconv.2 htx hx ha hb hab

/-- The running argmin choice `\tilde x_j ∈ \mathrm{Argmin}\{\phi^\lambda(u) : u ∈ \{x_1, ...,
x_j\}\}` stays in `\mathrm{dom}\,h` and satisfies (`ineq:txj`) for every `\tau ∈ [0, 1]`. -/
theorem tx_argmin_satisfies_ineq {f h : H → EReal} {f' : H → H} {M lam : ℝ}
    (ho : IsCncoOracle f h f' M) (x₀ : H) {x tx : ℕ → H} {j : ℕ}
    (hx : ∀ i ∈ Finset.Icc 1 (j + 1), h (x i) ≠ ⊤)
    (htx_mem : ∃ i ∈ Finset.Icc 1 j, tx j = x i)
    (htx_next_mem : ∃ i ∈ Finset.Icc 1 (j + 1), tx (j + 1) = x i)
    (htx_min : ∀ i ∈ Finset.Icc 1 (j + 1),
      proxObjective f h lam x₀ (tx (j + 1)) ≤ proxObjective f h lam x₀ (x i))
    {tau : ℝ} (htau : tau ∈ Icc (0 : ℝ) 1) :
    h (tx (j + 1)) ≠ ⊤ ∧
      (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
        tau * (proxObjective f h lam x₀ (tx j)).toReal +
          (1 - tau) * (proxObjective f h lam x₀ (x (j + 1))).toReal := by
  obtain ⟨k, hk, htx_next_eq⟩ := htx_next_mem
  refine ⟨by rw [htx_next_eq]; exact hx k hk, ?_⟩
  have hbot_next : proxObjective f h lam x₀ (tx (j + 1)) ≠ ⊥ :=
    proxObjective_ne_bot (ho.closedConvex_f.ne_bot _) (ho.closedConvex_h.ne_bot _) lam x₀
  obtain ⟨i, hi, htx_eq⟩ := htx_mem
  have hi_succ : i ∈ Finset.Icc 1 (j + 1) := Finset.Icc_subset_Icc_right (Nat.le_succ j) hi
  have hle_tx : (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
      (proxObjective f h lam x₀ (tx j)).toReal := by
    rw [htx_eq]
    exact EReal.toReal_le_toReal (htx_min i hi_succ) hbot_next
      (proxObjective_ne_top (ho.closedConvex_f.ne_bot _) (ho.dom_subset (hx i hi_succ))
        (ho.closedConvex_h.ne_bot _) (hx i hi_succ) lam x₀)
  have hsucc_mem : j + 1 ∈ Finset.Icc 1 (j + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos j, le_rfl⟩
  have hle_x : (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
      (proxObjective f h lam x₀ (x (j + 1))).toReal :=
    EReal.toReal_le_toReal (htx_min (j + 1) hsucc_mem) hbot_next
      (proxObjective_ne_top (ho.closedConvex_f.ne_bot _) (ho.dom_subset (hx (j + 1) hsucc_mem))
        (ho.closedConvex_h.ne_bot _) (hx (j + 1) hsucc_mem) lam x₀)
  have ha : 0 ≤ tau := htau.1
  have hb : 0 ≤ 1 - tau := by linarith [htau.2]
  nlinarith

/-! ### Primal-dual gap bound (`lem:tj`, `ineq:gap`) -/

section PdcpGapBounds

variable {f h : H → EReal} {f' : H → H} {lam : ℝ} {x₀ : H}
variable {tau : ℕ → ℝ} {Γ : ℕ → H → EReal} {x tx s : ℕ → H}

/-- Neither `f^*(s_j)` nor `(h^\lambda)^*(-s_j)` equals `\bot` along a PDCP run. -/
theorem pdcp_fenchelConjugate_ne_bot {M : ℝ} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    TauCeti.fenchelConjugate (innerₗ H) f (s j) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-s j) ≠ ⊥ :=
  ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ H) (ho.dom_subset (hr.h_x_ne_top hj)) (s j),
    TauCeti.fenchelConjugate_ne_bot (innerₗ H)
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hr.neg_s_mem_subdiff_proxReg hj)) (-s j)⟩

/-- Neither `f^*(s_j)` nor `(h^\lambda)^*(-s_j)` equals `\top` along a PDCP run. -/
theorem pdcp_fenchelConjugate_ne_top (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ}
    (hj : 1 ≤ j) :
    TauCeti.fenchelConjugate (innerₗ H) f (s j) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-s j) ≠ ⊤ :=
  ⟨ne_top_of_le_ne_top
      (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) (hr.s_mem_subdiff_Γ hj))
      (TauCeti.fenchelConjugate_antitone (innerₗ H) (hr.Γ_le_f hj) (s j)),
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H)
      (hr.neg_s_mem_subdiff_proxReg hj)⟩

/-- Conjugate identity `-m_j = \Gamma_j^*(s_j) + (h^\lambda)^*(-s_j)` from Fenchel–Young equality.
-/
theorem pdcp_modelVal_eq_neg_conjugates (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ}
    (hj : 1 ≤ j) :
    -(pdcpModelVal (Γ j) h lam x₀ (x j)).toReal =
      (TauCeti.fenchelConjugate (innerₗ H) (Γ j) (s j)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-s j)).toReal := by
  have hs := hr.s_mem_subdiff_Γ hj
  have hns := hr.neg_s_mem_subdiff_proxReg hj
  have h1 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hs
  have h2 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hns
  have hm : (pdcpModelVal (Γ j) h lam x₀ (x j)).toReal =
      (Γ j (x j)).toReal + (proxRegularizer h lam x₀ (x j)).toReal := by
    rw [pdcpModelVal_def, EReal.toReal_add (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hs)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hs)
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hns)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hns)]
  have hneg : innerₗ H (x j) (-s j) = -innerₗ H (x j) (s j) := map_neg (innerₗ H (x j)) (s j)
  linarith

/-- Real-valued form of the primal-dual gap certificate (`lem:tj`, `ineq:gap`):
`\phi^\lambda(\tilde x_j) + f^*(s_j) + (h^\lambda)^*(-s_j) ≤ t_j`. -/
theorem toReal_pdcp_primalDualGap_le {M : ℝ} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀ (tx j)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) f (s j)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-s j)).toReal ≤
      pdcpGap f h lam x₀ (Γ j) (x j) (tx j) := by
  have hle_real : (TauCeti.fenchelConjugate (innerₗ H) f (s j)).toReal ≤
      (TauCeti.fenchelConjugate (innerₗ H) (Γ j) (s j)).toReal :=
    EReal.toReal_le_toReal (TauCeti.fenchelConjugate_antitone (innerₗ H) (hr.Γ_le_f hj) (s j))
      (pdcp_fenchelConjugate_ne_bot ho hr hj).1
      (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) (hr.s_mem_subdiff_Γ hj))
  rw [pdcpGap_def]; linarith [pdcp_modelVal_eq_neg_conjugates hr hj]

/-- Extended-real primal-dual gap certificate (`lem:tj`, `ineq:gap`):
`\phi^\lambda(\tilde x_j) + f^*(s_j) + (h^\lambda)^*(-s_j) ≤ t_j`. -/
theorem pdcp_primalDualGap_le {M : ℝ} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    proxObjective f h lam x₀ (tx j) + TauCeti.fenchelConjugate (innerₗ H) f (s j) +
        TauCeti.fenchelConjugate (innerₗ H) (proxRegularizer h lam x₀) (-s j) ≤
      (pdcpGap f h lam x₀ (Γ j) (x j) (tx j) : EReal) := by
  have hobj_bot : proxObjective f h lam x₀ (tx j) ≠ ⊥ :=
    proxObjective_ne_bot (ho.closedConvex_f.ne_bot _) (ho.closedConvex_h.ne_bot _) lam x₀
  have hobj_top : proxObjective f h lam x₀ (tx j) ≠ ⊤ :=
    proxObjective_ne_top (ho.closedConvex_f.ne_bot _) (ho.dom_subset (hr.h_tx_ne_top hj))
      (ho.closedConvex_h.ne_bot _) (hr.h_tx_ne_top hj) lam x₀
  obtain ⟨hf_bot, hpr_bot⟩ := pdcp_fenchelConjugate_ne_bot ho hr hj
  obtain ⟨hf_top, hpr_top⟩ := pdcp_fenchelConjugate_ne_top hr hj
  rw [← EReal.coe_toReal hobj_top hobj_bot, ← EReal.coe_toReal hf_top hf_bot,
    ← EReal.coe_toReal hpr_top hpr_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact toReal_pdcp_primalDualGap_le ho hr hj

/-- Upper bound `t_1 ≤ 2 M ‖x_1 - x_0‖` on the first-step cutting-plane gap. -/
theorem pdcpGap_one_le {M : ℝ} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ tau Γ x tx s) :
    pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) ≤ 2 * M * ‖x 1 - x₀‖ := by
  have hx1 : h (x 1) ≠ ⊤ := hr.h_x_ne_top le_rfl
  rw [pdcpGap_def, hr.tx_one, hr.Γ_one,
    toReal_proxObjective_eq_add (ho.closedConvex_f.ne_bot _) (ho.dom_subset hx1)
      (ho.closedConvex_h.ne_bot _) hx1,
    toReal_pdcpModelVal (erealLinearization_ne_bot _ _ _ _) (erealLinearization_ne_top _ _ _ _)
      (ho.closedConvex_h.ne_bot _) hx1, toReal_erealLinearization]
  linarith [toReal_sub_linearization_le ho hx1 hr.h_x₀_ne_top]

end PdcpGapBounds

/-! ### Quadratic growth for bundle models (`lem:Gamma`, `ineq:bGammaj`) -/

/-- Strong-convexity quadratic growth for the aggregated bundle model `\bar \Gamma_j` of a GBM
step (`lem:Gamma`, `ineq:bGammaj`), yielding both the extended-real bound on all of `H` and the
real-valued bound on `\mathrm{dom}\,h`. -/
theorem gbm_quad_growth {f h : H → EReal} {f' : H → H} {lam tau : ℝ} {x₀ x_j : H}
    {Γ_j Γ_next : H → EReal}
    (hh : IsClosedConvex h) (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤) (hx : h x_j ≠ ⊤)
    (hg : IsGbmStep f h f' lam tau x₀ x_j Γ_j Γ_next) :
    ∃ Γbar : H → EReal,
      IsClosedConvex Γbar ∧
      (∀ u, Γbar u ≤ f u) ∧
      (∀ u, (tau : EReal) * Γbar u +
        ((1 - tau : ℝ) : EReal) * erealLinearization f f' x_j u ≤ Γ_next u) ∧
      (∀ u, pdcpModelVal Γ_j h lam x₀ x_j + ((‖u - x_j‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        Γbar u + proxRegularizer h lam x₀ u) ∧
      (∀ u, h u ≠ ⊤ →
        (pdcpModelVal Γ_j h lam x₀ x_j).toReal + ‖u - x_j‖ ^ 2 / (2 * lam) ≤
          (Γbar u + proxRegularizer h lam x₀ u).toReal) := by
  obtain ⟨Γbar, hΓbar_cc, hΓbar_le, hΓbar_eq, hΓbar_min, hΓbar_comb⟩ := hg.exists_bar
  have hΓbar_xj_top : Γbar x_j ≠ ⊤ := ne_top_of_le_ne_top (hdom x_j hx) (hΓbar_le x_j)
  have hΓ_xj_top : Γ_j x_j ≠ ⊤ := by rwa [← hΓbar_eq]
  have hm_real : (pdcpModelVal Γ_j h lam x₀ x_j).toReal =
      (Γbar x_j).toReal + (proxRegularizer h lam x₀ x_j).toReal := by
    rw [toReal_pdcpModelVal (hg.closedConvex_curr.ne_bot x_j) hΓ_xj_top (hh.ne_bot x_j) hx,
      hΓbar_eq]
  have hreal : ∀ u, h u ≠ ⊤ →
      (pdcpModelVal Γ_j h lam x₀ x_j).toReal + ‖u - x_j‖ ^ 2 / (2 * lam) ≤
        (Γbar u + proxRegularizer h lam x₀ u).toReal := by
    intro u hu
    have hΓbar_u_top : Γbar u ≠ ⊤ := ne_top_of_le_ne_top (hdom u hu) (hΓbar_le u)
    have hq := toReal_add_proxRegularizer_quad_growth hΓbar_cc.ne_bot hh.ne_bot
      hΓbar_cc.convex_epigraph hh.convex_epigraph hg.lam_pos hΓbar_xj_top hx hΓbar_min
      hΓbar_u_top hu
    rw [EReal.toReal_add hΓbar_u_top (hΓbar_cc.ne_bot u)
      ((proxRegularizer_ne_top_iff (hh.ne_bot u) lam x₀).mpr hu)
      (proxRegularizer_ne_bot (hh.ne_bot u) lam x₀)]
    linarith
  refine ⟨Γbar, hΓbar_cc, hΓbar_le, hΓbar_comb, ?_, hreal⟩
  intro u
  by_cases hu : h u = ⊤
  · have hpr_top : proxRegularizer h lam x₀ u = ⊤ := by
      by_contra hne
      exact ((proxRegularizer_ne_top_iff (hh.ne_bot u) lam x₀).mp hne) hu
    rw [hpr_top, EReal.add_top_of_ne_bot (hΓbar_cc.ne_bot u)]
    exact le_top
  · have hΓbar_u_top : Γbar u ≠ ⊤ := ne_top_of_le_ne_top (hdom u hu) (hΓbar_le u)
    have hm_bot : pdcpModelVal Γ_j h lam x₀ x_j ≠ ⊥ :=
      pdcpModelVal_ne_bot (hg.closedConvex_curr.ne_bot x_j) (hh.ne_bot x_j)
    have hm_top : pdcpModelVal Γ_j h lam x₀ x_j ≠ ⊤ :=
      (pdcpModelVal_ne_top_iff (hg.closedConvex_curr.ne_bot x_j) (hh.ne_bot x_j)).mpr
        ⟨hΓ_xj_top, hx⟩
    have hrhs_bot : Γbar u + proxRegularizer h lam x₀ u ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨hΓbar_cc.ne_bot u, proxRegularizer_ne_bot (hh.ne_bot u) lam x₀⟩
    have hrhs_top : Γbar u + proxRegularizer h lam x₀ u ≠ ⊤ :=
      (ereal_add_ne_top_iff (hΓbar_cc.ne_bot u)
        (proxRegularizer_ne_bot (hh.ne_bot u) lam x₀)).mpr
        ⟨hΓbar_u_top, (proxRegularizer_ne_top_iff (hh.ne_bot u) lam x₀).mpr hu⟩
    rw [← EReal.coe_toReal hm_top hm_bot, ← EReal.coe_add, ← EReal.coe_toReal hrhs_top hrhs_bot,
      EReal.coe_le_coe_iff]
    exact hreal u hu

/-! ### Convergence analysis and iteration complexity (`prop:inner`) -/

section PdcpConvergence

variable {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
variable {Γ : ℕ → H → EReal} {x tx s : ℕ → H}

/-- One-step weighted model recurrence with `\tau_j = j / (j + 2)` (`prop:inner`):
`A_j m_j + (j + 1) \phi^\lambda(x_{j+1}) - 8 \lambda M^2 ≤ A_{j+1} m_{j+1}`. -/
theorem pdcp_step_recurrence (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    triWeight j * (pdcpModelVal (Γ j) h lam x₀ (x j)).toReal +
        ((j : ℝ) + 1) * (proxObjective f h lam x₀ (x (j + 1))).toReal - 8 * lam * M ^ 2 ≤
      triWeight (j + 1) * (pdcpModelVal (Γ (j + 1)) h lam x₀ (x (j + 1))).toReal := by
  have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
  have hlam : 0 < lam := hr.lam_pos
  have hx_j : h (x j) ≠ ⊤ := hr.h_x_ne_top hj
  have hx_next : h (x (j + 1)) ≠ ⊤ := hr.h_x_ne_top hj1
  have hf_next : f (x (j + 1)) ≠ ⊤ := ho.dom_subset hx_next
  obtain ⟨Γbar, hΓbar_cc, hΓbar_le, hcomb, _, hquad⟩ :=
    gbm_quad_growth ho.closedConvex_h (fun u hu ↦ ho.dom_subset hu) hx_j (hr.gbmStep hj)
  have hΓbar_top : Γbar (x (j + 1)) ≠ ⊤ := ne_top_of_le_ne_top hf_next (hΓbar_le _)
  have hΓbar_bot : Γbar (x (j + 1)) ≠ ⊥ := hΓbar_cc.ne_bot _
  have hΓ1_top : Γ (j + 1) (x (j + 1)) ≠ ⊤ := ne_top_of_le_ne_top hf_next (hr.Γ_le_f hj1 _)
  have hΓ1_bot : Γ (j + 1) (x (j + 1)) ≠ ⊥ := (hr.closedConvex_Γ hj1).ne_bot _
  set pr := (proxRegularizer h lam x₀ (x (j + 1))).toReal
  set gb := (Γbar (x (j + 1))).toReal
  set ell := linearization f f' (x j) (x (j + 1))
  have hcomb_real : pdcpWeight j * gb + (1 - pdcpWeight j) * ell ≤
      (Γ (j + 1) (x (j + 1))).toReal := by
    have hc := hcomb (x (j + 1))
    rw [← EReal.coe_toReal hΓbar_top hΓbar_bot, erealLinearization_def, ← EReal.coe_mul,
      ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_toReal hΓ1_top hΓ1_bot,
      EReal.coe_le_coe_iff] at hc
    exact hc
  have hm_next : (pdcpModelVal (Γ (j + 1)) h lam x₀ (x (j + 1))).toReal =
      (Γ (j + 1) (x (j + 1))).toReal + pr :=
    toReal_pdcpModelVal hΓ1_bot hΓ1_top (ho.closedConvex_h.ne_bot _) hx_next
  have hbar_next : (Γbar (x (j + 1)) + proxRegularizer h lam x₀ (x (j + 1))).toReal = gb + pr :=
    EReal.toReal_add hΓbar_top hΓbar_bot
      ((proxRegularizer_ne_top_iff (ho.closedConvex_h.ne_bot _) lam x₀).mpr hx_next)
      (proxRegularizer_ne_bot (ho.closedConvex_h.ne_bot _) lam x₀)
  have hscaled : triWeight j * (gb + pr) + ((j : ℝ) + 1) * (ell + pr) ≤
      triWeight (j + 1) * (pdcpModelVal (Γ (j + 1)) h lam x₀ (x (j + 1))).toReal := by
    have hadd : pdcpWeight j * (gb + pr) + (1 - pdcpWeight j) * (ell + pr) ≤
        (pdcpModelVal (Γ (j + 1)) h lam x₀ (x (j + 1))).toReal := by rw [hm_next]; linarith
    have hmul := mul_le_mul_of_nonneg_left hadd (le_of_lt (triWeight_pos hj1))
    have hlhs : triWeight (j + 1) * (pdcpWeight j * (gb + pr) + (1 - pdcpWeight j) * (ell + pr)) =
        triWeight j * (gb + pr) + ((j : ℝ) + 1) * (ell + pr) := by
      rw [mul_add, ← mul_assoc, triWeight_succ_mul_pdcpWeight, ← mul_assoc,
        triWeight_succ_mul_one_sub_pdcpWeight]
    linarith
  have hq := hquad (x (j + 1)) hx_next
  rw [hbar_next] at hq
  have hq_mul : triWeight j * (pdcpModelVal (Γ j) h lam x₀ (x j)).toReal +
      triWeight j / (2 * lam) * ‖x (j + 1) - x j‖ ^ 2 ≤ triWeight j * (gb + pr) := by
    have h1 := mul_le_mul_of_nonneg_left hq (le_of_lt (triWeight_pos hj))
    have hrew : triWeight j * (‖x (j + 1) - x j‖ ^ 2 / (2 * lam)) =
        triWeight j / (2 * lam) * ‖x (j + 1) - x j‖ ^ 2 := by ring
    linarith
  have hlin_mul : ((j : ℝ) + 1) * (proxObjective f h lam x₀ (x (j + 1))).toReal -
      2 * ((j : ℝ) + 1) * M * ‖x (j + 1) - x j‖ ≤ ((j : ℝ) + 1) * (ell + pr) := by
    have hlin := toReal_sub_linearization_le ho hx_next hx_j
    have hobj := toReal_proxObjective_eq_add (ho.closedConvex_f.ne_bot _) hf_next
      (ho.closedConvex_h.ne_bot _) hx_next lam x₀
    have h1 : (proxObjective f h lam x₀ (x (j + 1))).toReal - 2 * M * ‖x (j + 1) - x j‖ ≤
        ell + pr := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    linarith
  have hAj_pos : 0 < triWeight j := triWeight_pos hj
  have hyoung := mul_sub_mul_sq_le (b := triWeight j / (2 * lam)) (by positivity)
    (2 * ((j : ℝ) + 1) * M) ‖x (j + 1) - x j‖
  have hconst : (2 * ((j : ℝ) + 1) * M) ^ 2 / (4 * (triWeight j / (2 * lam))) ≤
      8 * lam * M ^ 2 := by
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_ne : (j : ℝ) ≠ 0 := by linarith
    have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    have hsimp : (2 * ((j : ℝ) + 1) * M) ^ 2 / (4 * (triWeight j / (2 * lam))) =
        4 * lam * M ^ 2 * (((j : ℝ) + 1) / (j : ℝ)) := by
      rw [triWeight_def]; field_simp [hj_ne, hj1_ne, ne_of_gt hlam]; ring
    rw [hsimp]
    have hratio : ((j : ℝ) + 1) / (j : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hfac : 0 ≤ 4 * lam * M ^ 2 := by positivity
    nlinarith
  linarith

/-- Weighted gap bound (`ineq:Aj-tj`): `A_j t_j ≤ A_1 t_1 + 8 \lambda M^2 (j - 1)`. -/
theorem pdcp_triWeight_mul_gap_le (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    triWeight j * pdcpGap f h lam x₀ (Γ j) (x j) (tx j) ≤
      triWeight 1 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) +
        8 * lam * M ^ 2 * ((j : ℝ) - 1) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have htx_step := mul_le_mul_of_nonneg_left (hr.tx_ineq hk)
      (le_of_lt (triWeight_pos (Nat.succ_pos k)))
    have htx_rew :
        triWeight (k + 1) * (pdcpWeight k * (proxObjective f h lam x₀ (tx k)).toReal +
            (1 - pdcpWeight k) * (proxObjective f h lam x₀ (x (k + 1))).toReal) =
          triWeight k * (proxObjective f h lam x₀ (tx k)).toReal +
            ((k : ℝ) + 1) * (proxObjective f h lam x₀ (x (k + 1))).toReal := by
      rw [mul_add, ← mul_assoc, triWeight_succ_mul_pdcpWeight, ← mul_assoc,
        triWeight_succ_mul_one_sub_pdcpWeight]
    have hrec := pdcp_step_recurrence ho hr hk
    rw [pdcpGap_def, mul_sub]; rw [pdcpGap_def, mul_sub] at ih; push_cast; linarith

/-- Convergence rate of PDCP (`prop:inner`, `ineq:tj`):
`t_j ≤ 2 t_1 / (j(j + 1)) + 16 \lambda M^2 / (j + 1)` for every `j ≥ 1`. -/
theorem pdcp_gap_le (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx s) {j : ℕ} (hj : 1 ≤ j) :
    pdcpGap f h lam x₀ (Γ j) (x j) (tx j) ≤
      2 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) / ((j : ℝ) * ((j : ℝ) + 1)) +
        16 * lam * M ^ 2 / ((j : ℝ) + 1) := by
  have hlam : 0 < lam := hr.lam_pos
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hbound := pdcp_triWeight_mul_gap_le ho hr hj
  rw [triWeight_one, one_mul] at hbound
  have hle : triWeight j * pdcpGap f h lam x₀ (Γ j) (x j) (tx j) ≤
      pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) + 8 * lam * M ^ 2 * (j : ℝ) := by
    have : 0 ≤ 8 * lam * M ^ 2 := by positivity
    nlinarith
  have hdiv := (le_div_iff₀' (triWeight_pos hj)).mpr hle
  have hrhs : (pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) + 8 * lam * M ^ 2 * (j : ℝ)) / triWeight j =
      2 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) / ((j : ℝ) * ((j : ℝ) + 1)) +
        16 * lam * M ^ 2 / ((j : ℝ) + 1) := by
    rw [triWeight_def]; field_simp [ne_of_gt hj_pos, ne_of_gt hj1_pos]; ring
  linarith

/-- Iteration complexity of PDCP (`prop:inner`): once `j ≥ √(4 t_1 / ε) + 32 \lambda M^2 / ε`,
the cutting-plane gap satisfies `t_j ≤ ε`. -/
theorem pdcp_iteration_complexity {ε : ℝ} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx s) (hε : 0 < ε) {j : ℕ} (hj : 1 ≤ j)
    (hj_ge : Real.sqrt (4 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) / ε) +
        32 * lam * M ^ 2 / ε ≤ (j : ℝ)) :
    pdcpGap f h lam x₀ (Γ j) (x j) (tx j) ≤ ε := by
  set t₁ := pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1)
  have ht₁ : 0 ≤ t₁ := hr.pdcpGap_nonneg ho le_rfl
  have hlam : 0 < lam := hr.lam_pos
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hterm1 : 2 * t₁ / ((j : ℝ) * ((j : ℝ) + 1)) ≤ ε / 2 := by
    have hsqrt_le : Real.sqrt (4 * t₁ / ε) ≤ (j : ℝ) := by
      have : 0 ≤ 32 * lam * M ^ 2 / ε := by positivity
      linarith
    have hsq : 4 * t₁ / ε ≤ (j : ℝ) ^ 2 := by
      have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at h1
    have h4 : 4 * t₁ ≤ (j : ℝ) ^ 2 * ε := (div_le_iff₀ hε).mp hsq
    rw [div_le_iff₀ (mul_pos hj_pos hj1_pos)]; nlinarith
  have hterm2 : 16 * lam * M ^ 2 / ((j : ℝ) + 1) ≤ ε / 2 := by
    have hlin_le : 32 * lam * M ^ 2 / ε ≤ (j : ℝ) := by
      have : 0 ≤ Real.sqrt (4 * t₁ / ε) := Real.sqrt_nonneg _
      linarith
    have h32 : 32 * lam * M ^ 2 ≤ (j : ℝ) * ε := (div_le_iff₀ hε).mp hlin_le
    rw [div_le_iff₀ hj1_pos]; nlinarith
  linarith [pdcp_gap_le ho hr hj]

/-- Existential iteration complexity of PDCP (`prop:inner`): there exists an iteration `j ≥ 1` with
`j ≤ √(4 t_1 / ε) + 32 \lambda M^2 / ε + 1` such that `t_j ≤ ε`. -/
theorem exists_pdcp_iteration_complexity {ε : ℝ} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx s) (hε : 0 < ε) :
    ∃ j : ℕ, 1 ≤ j ∧
      (j : ℝ) ≤ Real.sqrt (4 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) / ε) +
        32 * lam * M ^ 2 / ε + 1 ∧
      pdcpGap f h lam x₀ (Γ j) (x j) (tx j) ≤ ε := by
  set R := Real.sqrt (4 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) / ε) + 32 * lam * M ^ 2 / ε
  have hlam : 0 < lam := hr.lam_pos
  have hM : 0 < M := ho.M_pos
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ Real.sqrt (4 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) / ε) := Real.sqrt_nonneg _
    have h2 : 0 < 32 * lam * M ^ 2 / ε := by positivity
    linarith
  exact ⟨Nat.ceil R, Nat.ceil_pos.mpr hR_pos, le_of_lt (Nat.ceil_lt_add_one (le_of_lt hR_pos)),
    pdcp_iteration_complexity ho hr hε (Nat.ceil_pos.mpr hR_pos) (Nat.le_ceil R)⟩

end PdcpConvergence

end HilbertSpace

end Papers.arxiv_2412_00585
