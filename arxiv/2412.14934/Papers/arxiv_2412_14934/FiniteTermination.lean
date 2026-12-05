module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_14934.BasisIndicators
public import Papers.arxiv_2412_14934.PTFM2Global

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite Termination, Activating Conditions, and Exact Complexity

Formalizes the finite-termination procedure, activating inequalities, general predictor–corrector
iteration bound, and `TPTFM`/`ACPTFM`/`PTFM2` exact-recovery complexity (`arXiv:2412.14934v1`,
Sections 4 and 7).

## Main declarations
- `primalIndicator`, `dualIndicator`, `primalDualIndicator`, `optXStarMin`, `optSStarMin`,
  `optPiStar`, `IsNonDegenerateOpt.to_isUniqueStrictCompOpt`, `duality_gap_optBasis`,
  `optBasis_strict_sep_primal`, `optBasis_strict_sep_dual`, `optBasis_strict_sep_primalDual`.
- `finite_termination_of_indicator`, `finite_termination_primal`, `finite_termination_dual`,
  `finite_termination_primalDual`, `awake_primal_sum_ge`, `awake_dual_sum_ge`,
  `awake_primalDual_sum_ge`, `awake_conditions`, `awakeIndicatorXS`, `one_le_awakeIndicatorXS`.
- `IsDecayPCStep`, `initComplexityRatio`, `exactComplexityBound`, `IsFinTermZone`,
  `RecoversOptBasis`, `exists_finite_termination_of_decayPCSeq`, `IsTPTFMSeq.exists_tau_and_lt`,
  `IsTPTFMSeq.local_quad_decay`, `cor_complex_tptfm`, `cor_complex_acptfm`, `cor_complex_ptfm2`,
  `exists_finite_termination_witness_fin1_fin2`, `cor_complex_tptfm_zero_tol_counterexample`.

## Source correspondence
Compiled source `arXiv:2412.14934v1` (`main.tex`):
- `\label{th-Quad}`: `IsTPTFMSeq.exists_tau_and_lt`,
  `IsTPTFMSeq.local_quad_decay`.
- `\label{sc-Fin}`, `\label{th-Fin}`:
  `primalIndicator`, `dualIndicator`, `primalDualIndicator`, `optXStarMin`, `optSStarMin`,
  `optPiStar`, `IsNonDegenerateOpt.to_isUniqueStrictCompOpt`, `duality_gap_optBasis`,
  `finite_termination_of_indicator`, `finite_termination_primal`, `finite_termination_dual`,
  `finite_termination_primalDual`, `IsFinTermZone`, `RecoversOptBasis`.
- `\label{cor-Complex}`, `\label{eq-Comp}`: `IsDecayPCStep`, `initComplexityRatio`,
  `exactComplexityBound`, `exists_finite_termination_of_decayPCSeq`, `cor_complex_tptfm`,
  `cor_complex_acptfm`, `cor_complex_ptfm2`, `cor_complex_tptfm_zero_tol_counterexample`.
- `\label{th-Awake}`, `\label{eq-AwakeXS}`:
  `awake_primal_sum_ge`, `awake_dual_sum_ge`, `awake_primalDual_sum_ge`, `awake_conditions`,
  `awakeIndicatorXS`, `one_le_awakeIndicatorXS`.

## Formalization Notes
Step a) of `\label{met-AffinePT}` (`main.tex:431`) allows $\beta_k \in [0, \beta)$, and Step c)
(`main.tex:442`) leaves $\alpha_k$ as an approximate minimum without corrector-phase complexity
analysis; without a uniform lower bound $0 < \beta_{\min} \le \beta_k$, `\label{cor-Complex}` fails
(`cor_complex_tptfm_zero_tol_counterexample`). `cor_complex_tptfm` assumes $0 < \beta_{\min} \le
\beta_k$ (and $\Delta_\psi$ evaluated at $\beta_{\min}$); `cor_complex_acptfm` and
`cor_complex_ptfm2` use constant $\beta = r / (2 + r) > 0$. See `README.md#formalization-notes`
§3.
-/

@[expose] public section

namespace Papers.arxiv_2412_14934
open scoped Matrix

/-! ### 1. Indicator Vectors, Optimal Minima, and Bridge to `IsNonDegenerateOpt` -/

section IndicatorsAndMinima
variable {n : Type*}

/-- Primal finite-termination indicator vector `a = x`. -/
def primalIndicator (x : n → ℝ) : n → ℝ := x
lemma primalIndicator_def (x : n → ℝ) : primalIndicator x = x := rfl
@[simp, grind =] lemma primalIndicator_apply (x : n → ℝ) (i) : primalIndicator x i = x i := rfl
/-- Dual finite-termination indicator vector `a_i = (s_i)⁻¹`. -/
noncomputable def dualIndicator (s : n → ℝ) : n → ℝ := fun i ↦ (s i)⁻¹
lemma dualIndicator_def (s : n → ℝ) : dualIndicator s = fun i ↦ (s i)⁻¹ := rfl
@[simp, grind =] lemma dualIndicator_apply (s : n → ℝ) (i) : dualIndicator s i = (s i)⁻¹ := rfl
/-- Primal–dual finite-termination indicator vector `a_i = x_i / s_i`. -/
noncomputable def primalDualIndicator (x s : n → ℝ) : n → ℝ := fun i ↦ x i / s i
lemma primalDualIndicator_def (x s : n → ℝ) : primalDualIndicator x s = fun i ↦ x i / s i := rfl
@[simp, grind =] lemma primalDualIndicator_apply (x s : n → ℝ) (i) :
    primalDualIndicator x s i = x i / s i := rfl

section OptMinDefs
variable {m : Type*} [Fintype m] [Fintype n]
variable {A : Matrix m n ℝ} {b : m → ℝ} {c xStar sStar : n → ℝ} {yStar : m → ℝ}

/-- Minimum positive coordinate of `xStar` over `optBasis xStar` (defaulting to `0` if empty). -/
noncomputable def optXStarMin (xStar : n → ℝ) : ℝ :=
  if h : (optBasis xStar).Nonempty then (optBasis xStar).inf' h xStar else 0
lemma optXStarMin_def (xStar : n → ℝ) : optXStarMin xStar =
    if h : (optBasis xStar).Nonempty then (optBasis xStar).inf' h xStar else 0 := rfl
/-- Minimum coordinate of `sStar` outside `optBasis xStar` (defaulting to `0` if empty). -/
noncomputable def optSStarMin (xStar sStar : n → ℝ) : ℝ := by
  classical exact if h : (optBasis xStar)ᶜ.Nonempty then (optBasis xStar)ᶜ.inf' h sStar else 0
lemma optSStarMin_def [DecidableEq n] (xStar sStar : n → ℝ) : optSStarMin xStar sStar =
    if h : (optBasis xStar)ᶜ.Nonempty then (optBasis xStar)ᶜ.inf' h sStar else 0 := by
  unfold optSStarMin; convert rfl
/-- Product `π_* = x^*_min * s^*_min` of optimal basic primal and nonbasic slack minima. -/
noncomputable def optPiStar (xStar sStar : n → ℝ) : ℝ :=
  optXStarMin xStar * optSStarMin xStar sStar
lemma optPiStar_def (xStar sStar : n → ℝ) :
    optPiStar xStar sStar = optXStarMin xStar * optSStarMin xStar sStar := rfl
theorem optXStarMin_le_of_mem {i} (hi : i ∈ optBasis xStar) : optXStarMin xStar ≤ xStar i := by
  rw [optXStarMin_def, dite_eq_left_of_eq_true (eq_true ⟨i, hi⟩)]; exact Finset.inf'_le xStar hi
theorem optSStarMin_le_of_notMem {j} (hj : j ∉ optBasis xStar) :
    optSStarMin xStar sStar ≤ sStar j := by
  classical
  have hjc : j ∈ (optBasis xStar)ᶜ := Finset.mem_compl.mpr hj
  rw [optSStarMin_def, dite_eq_left_of_eq_true (eq_true ⟨j, hjc⟩)]; exact Finset.inf'_le sStar hjc
theorem optXStarMin_nonneg (xStar : n → ℝ) : 0 ≤ optXStarMin xStar := by
  rw [optXStarMin_def]; split_ifs with hB
  exacts [le_of_lt ((Finset.lt_inf'_iff hB).mpr fun _ hi ↦ mem_optBasis_iff.mp hi), le_rfl]

section UniqueOptMin
variable (h : IsUniqueStrictCompOpt A b c xStar sStar yStar)
include h
theorem IsUniqueStrictCompOpt.optSStarMin_nonneg : 0 ≤ optSStarMin xStar sStar := by
  classical
  rw [optSStarMin_def]; split_ifs with hN
  exacts [(Finset.le_inf'_iff hN _).mpr fun j _ ↦ h.isPrimalDualOptimal.slack_nonneg j, le_rfl]
theorem IsUniqueStrictCompOpt.optPiStar_nonneg : 0 ≤ optPiStar xStar sStar :=
  mul_nonneg (optXStarMin_nonneg xStar) h.optSStarMin_nonneg
theorem IsUniqueStrictCompOpt.optBasis_nonempty [Nonempty m] : (optBasis xStar).Nonempty := by
  rw [← Finset.card_pos, card_optBasis_eq h]; exact Fintype.card_pos
theorem IsUniqueStrictCompOpt.optXStarMin_pos [Nonempty m] : 0 < optXStarMin xStar := by
  have hB := h.optBasis_nonempty; rw [optXStarMin_def, dite_eq_left_of_eq_true (eq_true hB)]
  exact (Finset.lt_inf'_iff hB).mpr fun _ hi ↦ mem_optBasis_iff.mp hi
theorem IsUniqueStrictCompOpt.optBasis_compl_nonempty [DecidableEq n]
    (hmn : Fintype.card m < Fintype.card n) : (optBasis xStar)ᶜ.Nonempty := by
  have hs := card_optBasis_eq h ▸ Finset.card_add_card_compl (optBasis xStar)
  exact Finset.card_pos.mp (by omega)
theorem IsUniqueStrictCompOpt.optSStarMin_pos (hmn : Fintype.card m < Fintype.card n) :
    0 < optSStarMin xStar sStar := by
  classical
  have hN := h.optBasis_compl_nonempty hmn
  rw [optSStarMin_def, dite_eq_left_of_eq_true (eq_true hN)]
  exact (Finset.lt_inf'_iff hN).mpr fun _ hj ↦ (notMem_optBasis_iff h).mp (Finset.mem_compl.mp hj)
theorem IsUniqueStrictCompOpt.optPiStar_pos [Nonempty m] (hmn : Fintype.card m < Fintype.card n) :
    0 < optPiStar xStar sStar := mul_pos h.optXStarMin_pos (h.optSStarMin_pos hmn)
/-- Converse positivity extraction from `0 < optPiStar xStar sStar`. -/
theorem IsUniqueStrictCompOpt.of_optPiStar_pos [DecidableEq n] (hpi : 0 < optPiStar xStar sStar) :
    (optBasis xStar).Nonempty ∧ (optBasis xStar)ᶜ.Nonempty ∧ 0 < optXStarMin xStar ∧
      0 < optSStarMin xStar sStar ∧ (∀ i ∈ optBasis xStar, optXStarMin xStar ≤ xStar i) ∧
      (∀ j ∉ optBasis xStar, optSStarMin xStar sStar ≤ sStar j) := by
  rw [optPiStar_def] at hpi
  have hx := pos_of_mul_pos_left hpi h.optSStarMin_nonneg
  have hs := pos_of_mul_pos_right hpi (optXStarMin_nonneg xStar)
  refine ⟨?_, ?_, hx, hs, fun _ ↦ optXStarMin_le_of_mem, fun _ ↦ optSStarMin_le_of_notMem⟩
  · by_contra hn; rw [optXStarMin_def, dite_eq_right_of_eq_false (eq_false hn)] at hx; linarith
  · by_contra hn; rw [optSStarMin_def, dite_eq_right_of_eq_false (eq_false hn)] at hs; linarith
end UniqueOptMin
end OptMinDefs

section NonDegenerateBridge
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
variable {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar : m ⊕ k → ℝ} {yStar : m → ℝ}
variable (h : IsNonDegenerateOpt A b c xStar sStar yStar)
include h
/-- Every partitioned non-degenerate optimal triple satisfies `IsUniqueStrictCompOpt`. -/
theorem IsNonDegenerateOpt.to_isUniqueStrictCompOpt :
    IsUniqueStrictCompOpt A b c xStar sStar yStar := by
  have hs_eq : sStar = LinearProgramming.dualSlack A c yStar := by
    rw [LinearProgramming.dualSlack_def, ← h.dual_eq, add_sub_cancel_right]
  refine isUniqueStrictCompOpt_iff.mpr ⟨⟨h.isPrimalOptimal, h.isDualOptimal, hs_eq⟩,
    fun x' s' y' h' ↦ ?_, fun u ↦ by
      rcases u with i | j <;> simp [h.sStarB_eq_zero, h.xStarN_eq_zero, h.xStarB_pos, h.sStarN_pos]⟩
  have hby := le_antisymm (h.isDualOptimal.dotProduct_le h'.isDualOptimal.isDualFeasible)
    (h'.isDualOptimal.dotProduct_le h.isDualOptimal.isDualFeasible)
  have hcs_star : ∀ u, LinearProgramming.dualSlack A c yStar u * xStar u = 0 := fun u ↦ by
    rw [← hs_eq]; rcases u with i | j <;> simp [h.sStarB_eq_zero, h.xStarN_eq_zero]
  have hcs' := (LinearProgramming.complementary_slackness_iff h.isPrimalOptimal.isPrimalFeasible
    h'.isDualOptimal.isDualFeasible).mp (hby ▸ (LinearProgramming.complementary_slackness_iff
      h.isPrimalOptimal.isPrimalFeasible h.isDualOptimal.isDualFeasible).mpr hcs_star)
  have hABy' : (basisMatrix A)ᵀ *ᵥ y' = c ∘ Sum.inl := by
    ext i; have hi := (mul_eq_zero.mp (hcs' (Sum.inl i))).resolve_right (h.xStarB_pos i).ne'
    rw [LinearProgramming.dualSlack_apply] at hi
    simpa [Matrix.mulVec, dotProduct, basisMatrix_apply] using (sub_eq_zero.mp hi).symm
  have hdetT := Matrix.isUnit_det_transpose _
    ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_basisMatrix)
  have hy' : y' = yStar := by
    rw [h.yStar_eq, ← hABy', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT,
      Matrix.one_mulVec]
  exact ⟨h.unique_primalOptimal h'.isPrimalOptimal, by rw [h'.dualSlack_eq, hy', ← hs_eq], hy'⟩
theorem IsNonDegenerateOpt.optBasis_eq_image_inl [DecidableEq k] :
    optBasis xStar = Finset.univ.image Sum.inl := by
  ext (i | j) <;> simp [mem_optBasis_iff, h.xStarB_pos, h.xStarN_eq_zero]
theorem IsNonDegenerateOpt.optXStarMin_eq_xStarMin [Nonempty m] :
    optXStarMin xStar = xStarMin xStar := by
  refine le_antisymm (le_xStarMin_iff.mpr fun i ↦
    optXStarMin_le_of_mem (mem_optBasis_iff.mpr (h.xStarB_pos i))) ?_
  have hB := h.to_isUniqueStrictCompOpt.optBasis_nonempty
  rw [optXStarMin_def, dite_eq_left_of_eq_true (eq_true hB), Finset.le_inf'_iff]
  rintro (i | j) hu
  exacts [xStarMin_le xStar i, by linarith [mem_optBasis_iff.mp hu, h.xStarN_eq_zero j]]
theorem IsNonDegenerateOpt.optSStarMin_eq_sStarMin [Nonempty k] :
    optSStarMin xStar sStar = sStarMin sStar := by
  classical
  refine le_antisymm (le_sStarMin_iff.mpr fun j ↦ optSStarMin_le_of_notMem (by
    rw [mem_optBasis_iff, h.xStarN_eq_zero j]; exact lt_irrefl 0)) ?_
  have hN := h.to_isUniqueStrictCompOpt.optBasis_compl_nonempty
    (by rw [Fintype.card_sum]; exact Nat.lt_add_of_pos_right Fintype.card_pos)
  rw [optSStarMin_def, dite_eq_left_of_eq_true (eq_true hN), Finset.le_inf'_iff]
  rintro (i | j) hu
  exacts [((Finset.mem_compl.mp hu) (mem_optBasis_iff.mpr (h.xStarB_pos i))).elim,
    sStarMin_le sStar j]
theorem IsNonDegenerateOpt.optPiStar_eq_piStar [Nonempty m] [Nonempty k] :
    optPiStar xStar sStar = piStar xStar sStar := by
  rw [optPiStar_def, piStar_def, h.optXStarMin_eq_xStarMin, h.optSStarMin_eq_sStarMin]
end NonDegenerateBridge
end IndicatorsAndMinima

/-! ### 2. Finite Termination and Activating Conditions -/

section FiniteTerminationAndAwake
variable {m n : Type*} [Fintype m] [Fintype n]
variable {A : Matrix m n ℝ} {b : m → ℝ} {c x s xStar sStar : n → ℝ} {y yStar : m → ℝ}

/-- Primal–dual activating indicator scalar `β(x, s)`. -/
noncomputable def awakeIndicatorXS [DecidableEq n] (m_card : ℕ) (x s : n → ℝ)
    (Bxs : Finset n) : ℝ :=
  (1 / (m_card : ℝ) ^ 3) * (∑ i ∈ Bxs, x i / s i) * (∑ i ∈ Bxsᶜ, x i / s i)⁻¹
lemma awakeIndicatorXS_def [DecidableEq n] (m_card : ℕ) (x s : n → ℝ) (Bxs : Finset n) :
    awakeIndicatorXS m_card x s Bxs =
      (1 / (m_card : ℝ) ^ 3) * (∑ i ∈ Bxs, x i / s i) * (∑ i ∈ Bxsᶜ, x i / s i)⁻¹ := rfl

/-- Duality-gap decomposition across `optBasis xStar` and `(optBasis xStar)ᶜ`. -/
theorem duality_gap_optBasis [DecidableEq n]
    (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (hx : A *ᵥ x = b) (hs : s + Aᵀ *ᵥ y = c) :
    (∑ j ∈ (optBasis xStar)ᶜ, sStar j * x j) +
      (∑ i ∈ optBasis xStar, s i * xStar i) = s ⬝ᵥ x := by
  have hss : s - sStar = -(Aᵀ *ᵥ (y - yStar)) := by
    rw [Matrix.mulVec_sub]; ext j; have h1 := congrFun hs j
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h1 ⊢
    rw [hopt.isPrimalDualOptimal.dualSlack_eq, LinearProgramming.dualSlack_apply]; linarith
  have horth : (s - sStar) ⬝ᵥ (x - xStar) = 0 := by
    rw [hss, neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_sub, hx, hopt.isPrimalDualOptimal.isPrimalOptimal.isPrimalFeasible.mulVec_eq,
      sub_self, dotProduct_zero, neg_zero]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at horth
  have h1 : sStar ⬝ᵥ x = ∑ j ∈ (optBasis xStar)ᶜ, sStar j * x j := by
    rw [dotProduct, ← Finset.sum_add_sum_compl (optBasis xStar) _, Finset.sum_eq_zero fun i hi ↦
      by rw [slack_eq_zero_of_mem_optBasis hopt hi, zero_mul], zero_add]
  have h2 : s ⬝ᵥ xStar = ∑ i ∈ optBasis xStar, s i * xStar i := by
    rw [dotProduct, ← Finset.sum_compl_add_sum (optBasis xStar) _, Finset.sum_eq_zero fun j hj ↦
      by rw [primal_eq_zero_of_notMem_optBasis hopt (Finset.mem_compl.mp hj), mul_zero], zero_add]
  have h3 : sStar ⬝ᵥ xStar = 0 := Finset.sum_eq_zero fun j _ ↦
    mul_comm (sStar j) (xStar j) ▸ comp_slack_of_isUniqueStrictCompOpt hopt j
  linarith

private lemma coord_strict_sep_aux {u_i w_i w_j uMin wMin cρ v0 gap : ℝ}
    (huMin : 0 < uMin) (hwMin : 0 < wMin) (hv0 : 0 < v0) (hwi : 0 < w_i) (hxs : cρ ≤ w_i * u_i)
    (hu_le : uMin * u_i ≤ gap) (hw_le : wMin * w_j ≤ gap) (hgap_lt : gap < v0)
    (hv0_sq : v0 ^ 2 < cρ * (uMin * wMin)) : w_j < w_i := by
  have h1 : cρ * uMin ≤ w_i * v0 := (mul_le_mul_of_nonneg_right hxs huMin.le).trans <|
    (show (w_i * u_i) * uMin = w_i * (uMin * u_i) by ring).le.trans <|
      mul_le_mul_of_nonneg_left (hu_le.trans hgap_lt.le) hwi.le
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hw_le (lt_trans hgap_lt (lt_of_mul_lt_mul_right
    (show v0 * v0 < (wMin * w_i) * v0 by nlinarith [mul_le_mul_of_nonneg_right h1 hwMin.le])
    hv0.le))) hwMin.le

private lemma awake_sum_ge_aux [DecidableEq n] {S : Finset n} {u w : n → ℝ}
    {uMin wMin cρ v0 gap : ℝ} (hu_pos : ∀ i ∈ S, 0 < u i) (huMin : 0 < uMin) (hwMin : 0 < wMin)
    (hgap_pos : 0 < gap) (hcρ : 0 ≤ cρ) (hxs : ∀ i ∈ S, cρ ≤ w i * u i)
    (hgapU : uMin * (∑ i ∈ S, u i) ≤ gap) (hgapW : wMin * (∑ j ∈ Sᶜ, w j) ≤ gap)
    (hgap_le : gap ≤ v0) (hv0_sq : v0 ^ 2 ≤ cρ * (uMin * wMin)) :
    (S.card : ℝ) ^ 2 * (∑ j ∈ Sᶜ, w j) ≤ ∑ i ∈ S, w i := by
  have hsum_inv : cρ * (∑ i ∈ S, (u i)⁻¹) ≤ ∑ i ∈ S, w i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦
      ((div_le_iff₀ (hu_pos i hi)).mpr (hxs i hi)).trans_eq' (div_eq_mul_inv _ _)
  have hharm : (S.card : ℝ) ^ 2 * uMin ≤ gap * (∑ i ∈ S, (u i)⁻¹) :=
    (mul_le_mul_of_nonneg_right (card_sq_le_sum_mul_sum_inv S u hu_pos) huMin.le).trans <|
      (show ((∑ i ∈ S, u i) * ∑ i ∈ S, (u i)⁻¹) * uMin =
        (uMin * ∑ i ∈ S, u i) * ∑ i ∈ S, (u i)⁻¹ by ring).le.trans <|
        mul_le_mul_of_nonneg_right hgapU
          (Finset.sum_nonneg fun i hi ↦ inv_nonneg.mpr (hu_pos i hi).le)
  exact le_of_mul_le_mul_left (a := gap * wMin) (by
    linarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hgapW hgap_pos.le).trans
        (by nlinarith : gap * gap ≤ cρ * (uMin * wMin))) (sq_nonneg (S.card : ℝ)),
      mul_le_mul_of_nonneg_left hharm (mul_nonneg hcρ hwMin.le),
      mul_le_mul_of_nonneg_left hsum_inv (mul_pos hgap_pos hwMin).le,
      show (gap * wMin) * ((S.card : ℝ) ^ 2 * ∑ j ∈ Sᶜ, w j) =
        (S.card : ℝ) ^ 2 * (gap * (wMin * ∑ j ∈ Sᶜ, w j)) by ring,
      show (S.card : ℝ) ^ 2 * (cρ * (uMin * wMin)) =
        (cρ * wMin) * ((S.card : ℝ) ^ 2 * uMin) by ring,
      show (cρ * wMin) * (gap * ∑ i ∈ S, (u i)⁻¹) =
        (gap * wMin) * (cρ * ∑ i ∈ S, (u i)⁻¹) by ring]) (mul_pos hgap_pos hwMin)

section UnderFinTerm
variable {v0 β : ℝ} {v : n → ℝ}
variable (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar)
variable (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
variable (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 3) (hδ : proxDelta x s v0 v ≤ β)
variable (hmu : targetMuStar v0 v < (1 - β) * optPiStar xStar sStar / ((Fintype.card n : ℝ) + 1))
include hopt hfeas hβ0 hβ1 hδ hmu

private lemma fin_term_core [DecidableEq n] :
    (optBasis xStar).Nonempty ∧ (optBasis xStar)ᶜ.Nonempty ∧
      0 < optXStarMin xStar ∧ 0 < optSStarMin xStar sStar ∧ 0 < s ⬝ᵥ x ∧
      optSStarMin xStar sStar * (∑ j ∈ (optBasis xStar)ᶜ, x j) ≤ s ⬝ᵥ x ∧
      optXStarMin xStar * (∑ i ∈ optBasis xStar, s i) ≤ s ⬝ᵥ x ∧
      v0 ^ 2 < (1 - β) * targetRho v0 v * (optXStarMin xStar * optSStarMin xStar sStar) ∧
      ∀ k : n, (1 - β) * targetRho v0 v ≤ x k * s k := by
  have hsf := hfeas.isStrictPrimalDualFeasible
  obtain ⟨hB, hN, hxMin, hsMin, -, -⟩ := hopt.of_optPiStar_pos <| pos_of_mul_pos_right
    ((div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (Fintype.card n : ℝ) + 1)).mp
      (lt_trans (targetMuStar_pos hfeas.isParabolicTarget) hmu)) (by linarith)
  have hsx_pos : 0 < s ⬝ᵥ x := by
    obtain ⟨i₀, _⟩ := hB; have : Nonempty n := ⟨i₀⟩
    exact Finset.sum_pos (fun k _ ↦ mul_pos (hsf.s_pos k) (hsf.x_pos k)) Finset.univ_nonempty
  have hgap := duality_gap_optBasis hopt hsf.primal_eq hsf.dual_eq
  have h1 : optSStarMin xStar sStar * (∑ j ∈ (optBasis xStar)ᶜ, x j) ≤
      ∑ j ∈ (optBasis xStar)ᶜ, sStar j * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
      (optSStarMin_le_of_notMem (Finset.mem_compl.mp hj)) (hsf.x_pos j).le
  have h2 : optXStarMin xStar * (∑ i ∈ optBasis xStar, s i) ≤
      ∑ i ∈ optBasis xStar, s i * xStar i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (optXStarMin_le_of_mem hi) (hsf.s_pos i).le
  have hmu' := hmu
  rw [targetMuStar_def, optPiStar_def, div_lt_iff₀ (sub_pos.mpr hfeas.isParabolicTarget)] at hmu'
  refine ⟨hB, hN, hxMin, hsMin, hsx_pos,
    by linarith [Finset.sum_nonneg fun i (_ : i ∈ optBasis xStar) ↦
      mul_nonneg (hsf.s_pos i).le (hopt.isPrimalDualOptimal.primal_nonneg i)],
    by linarith [Finset.sum_nonneg fun j (_ : j ∈ (optBasis xStar)ᶜ) ↦
      mul_nonneg (hopt.isPrimalDualOptimal.slack_nonneg j) (hsf.x_pos j).le],
    lt_of_lt_of_eq hmu' (by rw [targetRho_def]; ring), fun k ↦ ?_⟩
  nlinarith [xs_ge_of_proxDelta_le hfeas.residualVec_pos hβ0 (by linarith) hδ k, sq_nonneg (v k)]

private lemma strict_sep_inputs {i j : n} (hi : i ∈ optBasis xStar) (hj : j ∉ optBasis xStar) :
    0 < optXStarMin xStar ∧ 0 < optSStarMin xStar sStar ∧
      optXStarMin xStar * s i ≤ s ⬝ᵥ x ∧ optSStarMin xStar sStar * x j ≤ s ⬝ᵥ x ∧
      v0 ^ 2 < (1 - β) * targetRho v0 v * (optXStarMin xStar * optSStarMin xStar sStar) ∧
      ∀ k : n, (1 - β) * targetRho v0 v ≤ x k * s k := by
  classical
  obtain ⟨_, _, hxM, hsM, _, hgN, hgB, hv0_sq, hxs⟩ := fin_term_core hopt hfeas hβ0 hβ1 hδ hmu
  exact ⟨hxM, hsM, (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun k _ ↦ (hfeas.isStrictPrimalDualFeasible.s_pos k).le) hi) hxM.le).trans hgB,
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun k _ ↦ (hfeas.isStrictPrimalDualFeasible.x_pos k).le) (Finset.mem_compl.mpr hj))
      hsM.le).trans hgN, hv0_sq, hxs⟩
/-- Strict separation of primal coordinates across `optBasis xStar`. -/
theorem optBasis_strict_sep_primal {i j} (hi : i ∈ optBasis xStar) (hj : j ∉ optBasis xStar) :
    x j < x i := by
  obtain ⟨hxM, hsM, hsi, hxj, hv0_sq, hxs⟩ := strict_sep_inputs hopt hfeas hβ0 hβ1 hδ hmu hi hj
  exact coord_strict_sep_aux hxM hsM (pos_of_isParabolicTarget hfeas.isParabolicTarget)
    (hfeas.isStrictPrimalDualFeasible.x_pos i) (hxs i) hsi hxj hfeas.dotProduct_lt hv0_sq
/-- Strict separation of inverse dual slack coordinates `(s_k)⁻¹` across `optBasis xStar`. -/
theorem optBasis_strict_sep_dual {i j} (hi : i ∈ optBasis xStar) (hj : j ∉ optBasis xStar) :
    (s j)⁻¹ < (s i)⁻¹ := by
  obtain ⟨hxM, hsM, hsi, hxj, hv0_sq, hxs⟩ := strict_sep_inputs hopt hfeas hβ0 hβ1 hδ hmu hi hj
  exact inv_strictAnti₀ (hfeas.isStrictPrimalDualFeasible.s_pos i) (coord_strict_sep_aux hsM hxM
    (pos_of_isParabolicTarget hfeas.isParabolicTarget) (hfeas.isStrictPrimalDualFeasible.s_pos j)
    (mul_comm (x j) (s j) ▸ hxs j) hxj hsi hfeas.dotProduct_lt
    (mul_comm (optXStarMin xStar) (optSStarMin xStar sStar) ▸ hv0_sq))
/-- Strict separation of primal–dual ratios `x_k / s_k` across `optBasis xStar`. -/
theorem optBasis_strict_sep_primalDual {i j} (hi : i ∈ optBasis xStar) (hj : j ∉ optBasis xStar) :
    x j / s j < x i / s i := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact lt_trans (mul_lt_mul_of_pos_right (optBasis_strict_sep_primal hopt hfeas hβ0 hβ1 hδ hmu
    hi hj) (inv_pos.mpr (hfeas.isStrictPrimalDualFeasible.s_pos j)))
    (mul_lt_mul_of_pos_left (optBasis_strict_sep_dual hopt hfeas hβ0 hβ1 hδ hmu hi hj)
      (hfeas.isStrictPrimalDualFeasible.x_pos i))
/-- Exact finite termination for any of the three canonical indicators `x`, `s⁻¹`, or `x / s`. -/
theorem finite_termination_of_indicator [DecidableEq m] {a : n → ℝ} {B : Finset n}
    (ha : a ∈ ({primalIndicator x, dualIndicator s, primalDualIndicator x s} : Set (n → ℝ)))
    (hB : IsTrialBasis (Fintype.card m) a B) :
    B = optBasis xStar ∧ ∀ e : m ≃ {i // i ∈ B}, IsUnit (A.submatrix id (fun j ↦ (e j).1)) ∧
      (basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧ basisCandY A c B e = yStar) ∧
      IsPrimalDualOptimal A b c (basisCandX A b B e) (basisCandS A c B e) (basisCandY A c B e) := by
  have hsep : ∀ i ∈ optBasis xStar, ∀ j ∉ optBasis xStar, a j < a i := by
    rcases ha with rfl | rfl | rfl
    exacts [fun _ hi _ hj ↦ optBasis_strict_sep_primal hopt hfeas hβ0 hβ1 hδ hmu hi hj,
      fun _ hi _ hj ↦ optBasis_strict_sep_dual hopt hfeas hβ0 hβ1 hδ hmu hi hj,
      fun _ hi _ hj ↦ optBasis_strict_sep_primalDual hopt hfeas hβ0 hβ1 hδ hmu hi hj]
  rcases isTrialBasis_eq_of_strict_sep (card_optBasis_eq hopt) hsep hB with rfl
  exact ⟨rfl, fun e ↦ ⟨isUnit_submatrix_optBasis hopt e,
    ⟨basisCandX_optBasis_eq hopt e, basisCandS_optBasis_eq hopt e, basisCandY_optBasis_eq hopt e⟩,
    isPrimalDualOptimal_basisCand_optBasis hopt e⟩⟩
theorem finite_termination_primal [DecidableEq m] {B : Finset n}
    (hB : IsTrialBasis (Fintype.card m) (primalIndicator x) B) :
    B = optBasis xStar ∧ ∀ e : m ≃ {i // i ∈ B}, IsUnit (A.submatrix id (fun j ↦ (e j).1)) ∧
      (basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧ basisCandY A c B e = yStar) ∧
      IsPrimalDualOptimal A b c (basisCandX A b B e) (basisCandS A c B e) (basisCandY A c B e) :=
  finite_termination_of_indicator hopt hfeas hβ0 hβ1 hδ hmu (by simp) hB
theorem finite_termination_dual [DecidableEq m] {B : Finset n}
    (hB : IsTrialBasis (Fintype.card m) (dualIndicator s) B) :
    B = optBasis xStar ∧ ∀ e : m ≃ {i // i ∈ B}, IsUnit (A.submatrix id (fun j ↦ (e j).1)) ∧
      (basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧ basisCandY A c B e = yStar) ∧
      IsPrimalDualOptimal A b c (basisCandX A b B e) (basisCandS A c B e) (basisCandY A c B e) :=
  finite_termination_of_indicator hopt hfeas hβ0 hβ1 hδ hmu (by simp) hB
theorem finite_termination_primalDual [DecidableEq m] {B : Finset n}
    (hB : IsTrialBasis (Fintype.card m) (primalDualIndicator x s) B) :
    B = optBasis xStar ∧ ∀ e : m ≃ {i // i ∈ B}, IsUnit (A.submatrix id (fun j ↦ (e j).1)) ∧
      (basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧ basisCandY A c B e = yStar) ∧
      IsPrimalDualOptimal A b c (basisCandX A b B e) (basisCandS A c B e) (basisCandY A c B e) :=
  finite_termination_of_indicator hopt hfeas hβ0 hβ1 hδ hmu (by simp) hB

/-- Primal sum activating condition: `m ^ 2 * ∑ i ∈ Bxᶜ, x i ≤ ∑ i ∈ Bx, x i`. -/
theorem awake_primal_sum_ge [DecidableEq n] {Bx : Finset n}
    (hBx : IsTrialBasis (Fintype.card m) (primalIndicator x) Bx) :
    (Fintype.card m : ℝ) ^ 2 * (∑ i ∈ Bxᶜ, x i) ≤ ∑ i ∈ Bx, x i := by
  rcases isTrialBasis_eq_of_strict_sep (card_optBasis_eq hopt)
    (fun _ hi _ hj ↦ optBasis_strict_sep_primal hopt hfeas hβ0 hβ1 hδ hmu hi hj) hBx with rfl
  obtain ⟨_, _, hxM, hsM, hsx, hgN, hgB, hv0_sq, hxs⟩ := fin_term_core hopt hfeas hβ0 hβ1 hδ hmu
  exact card_optBasis_eq hopt ▸ awake_sum_ge_aux
    (fun i _ ↦ hfeas.isStrictPrimalDualFeasible.s_pos i) hxM hsM hsx
    (mul_nonneg (by linarith) (targetRho_pos hfeas.isParabolicTarget).le) (fun i _ ↦ hxs i)
    hgB hgN hfeas.dotProduct_lt.le hv0_sq.le
/-- Dual sum activating condition: `(n - m) ^ 2 * ∑ i ∈ Bs, s i ≤ ∑ i ∈ Bsᶜ, s i`. -/
theorem awake_dual_sum_ge [DecidableEq n] {Bs : Finset n}
    (hBs : IsTrialBasis (Fintype.card m) (dualIndicator s) Bs) :
    ((Fintype.card n : ℝ) - (Fintype.card m : ℝ)) ^ 2 * (∑ i ∈ Bs, s i) ≤ ∑ i ∈ Bsᶜ, s i := by
  rcases isTrialBasis_eq_of_strict_sep (card_optBasis_eq hopt)
    (fun _ hi _ hj ↦ optBasis_strict_sep_dual hopt hfeas hβ0 hβ1 hδ hmu hi hj) hBs with rfl
  obtain ⟨_, _, hxM, hsM, hsx, hgN, hgB, hv0_sq, hxs⟩ := fin_term_core hopt hfeas hβ0 hβ1 hδ hmu
  have hc : (Fintype.card m : ℝ) + (((optBasis xStar)ᶜ).card : ℝ) = (Fintype.card n : ℝ) := by
    exact_mod_cast card_optBasis_eq hopt ▸ Finset.card_add_card_compl (optBasis xStar)
  rw [show (Fintype.card n : ℝ) - Fintype.card m = ((optBasis xStar)ᶜ.card : ℝ) by linarith]
  simpa only [compl_compl] using awake_sum_ge_aux (S := (optBasis xStar)ᶜ)
    (fun j _ ↦ hfeas.isStrictPrimalDualFeasible.x_pos j) hsM hxM hsx
    (mul_nonneg (by linarith) (targetRho_pos hfeas.isParabolicTarget).le)
    (fun j _ ↦ mul_comm (x j) (s j) ▸ hxs j) hgN (by simpa only [compl_compl] using hgB)
    hfeas.dotProduct_lt.le (mul_comm (optXStarMin xStar) (optSStarMin xStar sStar) ▸ hv0_sq.le)
/-- Primal–dual ratio sum activating condition:
`m ^ 3 * ∑ i ∈ Bxsᶜ, (x i / s i) ≤ ∑ i ∈ Bxs, (x i / s i)`. -/
theorem awake_primalDual_sum_ge [DecidableEq n] {Bxs : Finset n}
    (hBxs : IsTrialBasis (Fintype.card m) (primalDualIndicator x s) Bxs) :
    (Fintype.card m : ℝ) ^ 3 * (∑ i ∈ Bxsᶜ, x i / s i) ≤ ∑ i ∈ Bxs, x i / s i := by
  rcases isTrialBasis_eq_of_strict_sep (card_optBasis_eq hopt)
    (fun _ hi _ hj ↦ optBasis_strict_sep_primalDual hopt hfeas hβ0 hβ1 hδ hmu hi hj) hBxs with rfl
  obtain ⟨_, _, hxMin, hsMin, hsx_pos, hgapN, hgapB, hv0_sq, hxs⟩ :=
    fin_term_core hopt hfeas hβ0 hβ1 hδ hmu
  have hsf := hfeas.isStrictPrimalDualFeasible; let B := optBasis xStar
  let uM := optXStarMin xStar; let wM := optSStarMin xStar sStar
  let cρ := (1 - β) * targetRho v0 v
  have hcρ_pos : 0 < cρ := mul_pos (by linarith) (targetRho_pos hfeas.isParabolicTarget)
  have hsq_le : ∀ {z : ℝ}, 0 ≤ z → z ≤ s ⬝ᵥ x → z ^ 2 ≤ cρ * (uM * wM) := fun hz hle ↦
    (show _ ≤ v0 ^ 2 by nlinarith [hsx_pos, hfeas.dotProduct_lt]).trans hv0_sq.le
  have hlow : cρ * (∑ i ∈ B, (s i ^ 2)⁻¹) ≤ ∑ i ∈ B, x i / s i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_right (hxs i) (inv_nonneg.mpr (sq_nonneg (s i)))).trans_eq
        (by field_simp [(hsf.s_pos i).ne'])
  have hB_bnd : (Fintype.card m : ℝ) ^ 3 * uM ≤ wM * (∑ i ∈ B, x i / s i) := by
    have hcs := card_optBasis_eq hopt ▸ card_cube_le_sum_sq_mul_sum_inv_sq B s fun i _ ↦ hsf.s_pos i
    have hsq := hsq_le (mul_nonneg hxMin.le (Finset.sum_nonneg fun i _ ↦ (hsf.s_pos i).le)) hgapB
    have h1 := (mul_le_mul_of_nonneg_right hcs (sq_nonneg uM)).trans <|
      (show ((∑ i ∈ B, s i) ^ 2 * ∑ i ∈ B, (s i ^ 2)⁻¹) * uM ^ 2 =
        (uM * ∑ i ∈ B, s i) ^ 2 * ∑ i ∈ B, (s i ^ 2)⁻¹ by ring).le.trans <|
        mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (sq_nonneg _))
    exact le_of_mul_le_mul_left (a := uM) (by
      linarith [h1, mul_le_mul_of_nonneg_left hlow (mul_pos hxMin hsMin).le,
        show uM * ((Fintype.card m : ℝ) ^ 3 * uM) = (Fintype.card m : ℝ) ^ 3 * uM ^ 2 by ring,
        show (cρ * (uM * wM)) * ∑ i ∈ B, (s i ^ 2)⁻¹ = (uM * wM) * (cρ * ∑ i ∈ B, (s i ^ 2)⁻¹) by
          ring,
        show (uM * wM) * ∑ i ∈ B, x i / s i = uM * (wM * ∑ i ∈ B, x i / s i) by ring]) hxMin
  have hN_xs : cρ * (∑ j ∈ Bᶜ, x j / s j) ≤ ∑ j ∈ Bᶜ, x j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
      (mul_le_mul_of_nonneg_right (hxs j) (div_pos (hsf.x_pos j) (hsf.s_pos j)).le).trans_eq
        (by field_simp [(hsf.s_pos j).ne'])
  have hN_sq : ∑ j ∈ Bᶜ, x j ^ 2 ≤ (∑ j ∈ Bᶜ, x j) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ ↦ (hsf.x_pos k).le) hj) (hsf.x_pos j).le
  have hN_bnd : wM * (∑ j ∈ Bᶜ, x j / s j) ≤ uM := by
    have hsq := hsq_le (mul_nonneg hsMin.le (Finset.sum_nonneg fun j _ ↦ (hsf.x_pos j).le)) hgapN
    exact le_of_mul_le_mul_left (a := cρ * wM) (by
      linarith [hsq, mul_le_mul_of_nonneg_left (hN_xs.trans hN_sq) (sq_nonneg wM),
        show (cρ * wM) * (wM * ∑ j ∈ Bᶜ, x j / s j) = wM ^ 2 * (cρ * ∑ j ∈ Bᶜ, x j / s j) by ring,
        show wM ^ 2 * (∑ j ∈ Bᶜ, x j) ^ 2 = (wM * ∑ j ∈ Bᶜ, x j) ^ 2 by ring])
      (mul_pos hcρ_pos hsMin)
  exact le_of_mul_le_mul_left (a := wM) (by
    linarith [mul_le_mul_of_nonneg_left hN_bnd (by positivity : 0 ≤ (Fintype.card m : ℝ) ^ 3),
      hB_bnd]) hsMin
/-- Bundled activating conditions for primal, dual, and primal–dual trial bases. -/
theorem awake_conditions [DecidableEq n] {Bx Bs Bxs : Finset n}
    (hBx : IsTrialBasis (Fintype.card m) (primalIndicator x) Bx)
    (hBs : IsTrialBasis (Fintype.card m) (dualIndicator s) Bs)
    (hBxs : IsTrialBasis (Fintype.card m) (primalDualIndicator x s) Bxs) :
    ((Fintype.card m : ℝ) ^ 2 * (∑ i ∈ Bxᶜ, x i) ≤ ∑ i ∈ Bx, x i) ∧
      (((Fintype.card n : ℝ) - (Fintype.card m : ℝ)) ^ 2 * (∑ i ∈ Bs, s i) ≤ ∑ i ∈ Bsᶜ, s i) ∧
      ((Fintype.card m : ℝ) ^ 3 * (∑ i ∈ Bxsᶜ, x i / s i) ≤ ∑ i ∈ Bxs, x i / s i) :=
  ⟨awake_primal_sum_ge hopt hfeas hβ0 hβ1 hδ hmu hBx,
    awake_dual_sum_ge hopt hfeas hβ0 hβ1 hδ hmu hBs,
    awake_primalDual_sum_ge hopt hfeas hβ0 hβ1 hδ hmu hBxs⟩
/-- Under finite-termination conditions, `1 ≤ awakeIndicatorXS (Fintype.card m) x s Bxs`. -/
theorem one_le_awakeIndicatorXS [DecidableEq n] {Bxs : Finset n}
    (hBxs : IsTrialBasis (Fintype.card m) (primalDualIndicator x s) Bxs) :
    1 ≤ awakeIndicatorXS (Fintype.card m) x s Bxs := by
  have hawake := awake_primalDual_sum_ge hopt hfeas hβ0 hβ1 hδ hmu hBxs
  have hBeq := isTrialBasis_eq_of_strict_sep (card_optBasis_eq hopt)
    (fun _ hi _ hj ↦ optBasis_strict_sep_primalDual hopt hfeas hβ0 hβ1 hδ hmu hi hj) hBxs
  obtain ⟨hB, hN, _, _, _, _, _, _, _⟩ := fin_term_core hopt hfeas hβ0 hβ1 hδ hmu
  have hm3 : (0 : ℝ) < (Fintype.card m : ℝ) ^ 3 := pow_pos (by
    rw [← card_optBasis_eq hopt]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hB)) 3
  have hsumN : 0 < ∑ i ∈ Bxsᶜ, x i / s i := hBeq ▸ Finset.sum_pos
    (fun j _ ↦ div_pos (hfeas.isStrictPrimalDualFeasible.x_pos j)
      (hfeas.isStrictPrimalDualFeasible.s_pos j)) hN
  rw [awakeIndicatorXS_def, show (1 / (Fintype.card m : ℝ) ^ 3) * (∑ i ∈ Bxs, x i / s i) *
      (∑ i ∈ Bxsᶜ, x i / s i)⁻¹ = (∑ i ∈ Bxs, x i / s i) /
        ((Fintype.card m : ℝ) ^ 3 * ∑ i ∈ Bxsᶜ, x i / s i) by field_simp [hm3.ne', hsumN.ne']]
  exact (one_le_div (mul_pos hm3 hsumN)).mpr hawake
end UnderFinTerm
end FiniteTerminationAndAwake

/-! ### 3. Complexity Engine and `TPTFM` Specialization -/

section ComplexityEngine
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Abstract predictor–corrector decay step for parabolic target-following methods. -/
def IsDecayPCStep (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r β γ Δψ : ℝ) (x s : n → ℝ)
    (y : m → ℝ) (v0 : ℝ) (v x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) : Prop :=
  IsFeasibleTargetPair A b c x s y v0 v ∧
  ((proxDelta x s v0 v ≤ β ∧ IsFeasibleTargetPair A b c x' s' y' v0' v' ∧
      funcProxPsi x' s' v0' v' ≤ Conic.nesterovOmegaStar r ∧
      targetMuStar v0' v' ≤ targetMuStar v0 v / (1 + γ)) ∨
    (β < proxDelta x s v0 v ∧ v0' = v0 ∧ v' = v ∧ IsFeasibleTargetPair A b c x' s' y' v0 v ∧
      funcProxPsi x' s' v0 v ≤ funcProxPsi x s v0 v - Δψ))
lemma isDecayPCStep_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r β γ Δψ : ℝ) (x s : n → ℝ)
    (y : m → ℝ) (v0 : ℝ) (v x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) :
    IsDecayPCStep A b c r β γ Δψ x s y v0 v x' s' y' v0' v' =
      (IsFeasibleTargetPair A b c x s y v0 v ∧ ((proxDelta x s v0 v ≤ β ∧
        IsFeasibleTargetPair A b c x' s' y' v0' v' ∧ funcProxPsi x' s' v0' v' ≤
          Conic.nesterovOmegaStar r ∧ targetMuStar v0' v' ≤ targetMuStar v0 v / (1 + γ)) ∨
        (β < proxDelta x s v0 v ∧ v0' = v0 ∧ v' = v ∧ IsFeasibleTargetPair A b c x' s' y' v0 v ∧
          funcProxPsi x' s' v0 v ≤ funcProxPsi x s v0 v - Δψ))) := rfl
@[simp, grind =] lemma isDecayPCStep_iff {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {r β γ Δψ : ℝ}
    {x s v x' s' v' : n → ℝ} {y y' : m → ℝ} {v0 v0' : ℝ} :
    IsDecayPCStep A b c r β γ Δψ x s y v0 v x' s' y' v0' v' ↔
      IsFeasibleTargetPair A b c x s y v0 v ∧ ((proxDelta x s v0 v ≤ β ∧
        IsFeasibleTargetPair A b c x' s' y' v0' v' ∧ funcProxPsi x' s' v0' v' ≤
          Conic.nesterovOmegaStar r ∧ targetMuStar v0' v' ≤ targetMuStar v0 v / (1 + γ)) ∨
        (β < proxDelta x s v0 v ∧ v0' = v0 ∧ v' = v ∧ IsFeasibleTargetPair A b c x' s' y' v0 v ∧
          funcProxPsi x' s' v0 v ≤ funcProxPsi x s v0 v - Δψ)) := .rfl

/-- Initial complexity ratio `(s_0 ⬝ᵥ x_0 + σ_0) ^ 2 / (x^*_min * s^*_min * σ_0)`. -/
noncomputable def initComplexityRatio [Nonempty n] (x0 s0 xStar sStar : n → ℝ) : ℝ :=
  (s0 ⬝ᵥ x0 + initSigma x0 s0) ^ 2 / (optXStarMin xStar * optSStarMin xStar sStar * initSigma x0 s0)
lemma initComplexityRatio_def [Nonempty n] (x0 s0 xStar sStar : n → ℝ) :
    initComplexityRatio x0 s0 xStar sStar = (s0 ⬝ᵥ x0 + initSigma x0 s0) ^ 2 /
      (optXStarMin xStar * optSStarMin xStar sStar * initSigma x0 s0) := rfl

/-- Optimal basis identification and candidate recovery from all three finite-termination
indicators (`primalIndicator x`, `dualIndicator s`, and `primalDualIndicator x s`). -/
def RecoversOptBasis [DecidableEq m] (A : Matrix m n ℝ) (b : m → ℝ)
    (c xStar sStar x s : n → ℝ) (yStar : m → ℝ) : Prop :=
  ∀ a ∈ ({primalIndicator x, dualIndicator s, primalDualIndicator x s} : Set (n → ℝ)),
    ∀ B : Finset n, IsTrialBasis (Fintype.card m) a B → ∀ e : m ≃ {i // i ∈ B},
      B = optBasis xStar ∧ basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧
        basisCandY A c B e = yStar ∧ IsPrimalDualOptimal A b c (basisCandX A b B e)
          (basisCandS A c B e) (basisCandY A c B e)
lemma recoversOptBasis_def [DecidableEq m] (A : Matrix m n ℝ) (b : m → ℝ)
    (c xStar sStar x s : n → ℝ) (yStar : m → ℝ) :
    RecoversOptBasis A b c xStar sStar x s yStar =
      (∀ a ∈ ({primalIndicator x, dualIndicator s, primalDualIndicator x s} : Set (n → ℝ)),
        ∀ B : Finset n, IsTrialBasis (Fintype.card m) a B → ∀ e : m ≃ {i // i ∈ B},
          B = optBasis xStar ∧ basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧
            basisCandY A c B e = yStar ∧ IsPrimalDualOptimal A b c (basisCandX A b B e)
              (basisCandS A c B e) (basisCandY A c B e)) := rfl
@[simp, grind =] lemma recoversOptBasis_iff [DecidableEq m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c xStar sStar x s : n → ℝ} {yStar : m → ℝ} :
    RecoversOptBasis A b c xStar sStar x s yStar ↔
      ∀ a ∈ ({primalIndicator x, dualIndicator s, primalDualIndicator x s} : Set (n → ℝ)),
        ∀ B : Finset n, IsTrialBasis (Fintype.card m) a B → ∀ e : m ≃ {i // i ∈ B},
          B = optBasis xStar ∧ basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧
            basisCandY A c B e = yStar ∧ IsPrimalDualOptimal A b c (basisCandX A b B e)
              (basisCandS A c B e) (basisCandY A c B e) := .rfl

/-- Polynomial-time exact finite-termination iteration bound. -/
noncomputable def exactComplexityBound [Nonempty n] (r Δψ cFactor : ℝ)
    (x0 s0 xStar sStar : n → ℝ) : ℝ :=
  (1 + Conic.nesterovOmegaStar r / Δψ) * (cFactor * Real.sqrt (Fintype.card n) *
    (1 + max 0 (Real.log (initComplexityRatio x0 s0 xStar sStar))) + 1)
lemma exactComplexityBound_def [Nonempty n] (r Δψ cFactor : ℝ) (x0 s0 xStar sStar : n → ℝ) :
    exactComplexityBound r Δψ cFactor x0 s0 xStar sStar =
      (1 + Conic.nesterovOmegaStar r / Δψ) * (cFactor * Real.sqrt (Fintype.card n) *
        (1 + max 0 (Real.log (initComplexityRatio x0 s0 xStar sStar))) + 1) := rfl

/-- Finite-termination centering and target-potential region at `β`. -/
def IsFinTermZone (x s xStar sStar : n → ℝ) (v0 : ℝ) (v : n → ℝ) (β : ℝ) : Prop :=
  proxDelta x s v0 v ≤ β ∧
    targetMuStar v0 v < (1 - β) * optPiStar xStar sStar / ((Fintype.card n : ℝ) + 1)
lemma isFinTermZone_def (x s xStar sStar : n → ℝ) (v0 : ℝ) (v : n → ℝ) (β : ℝ) :
    IsFinTermZone x s xStar sStar v0 v β = (proxDelta x s v0 v ≤ β ∧
      targetMuStar v0 v < (1 - β) * optPiStar xStar sStar / ((Fintype.card n : ℝ) + 1)) := rfl
@[simp, grind =] lemma isFinTermZone_iff {x s xStar sStar : n → ℝ} {v0 : ℝ} {v : n → ℝ} {β : ℝ} :
    IsFinTermZone x s xStar sStar v0 v β ↔ proxDelta x s v0 v ≤ β ∧
      targetMuStar v0 v < (1 - β) * optPiStar xStar sStar / ((Fintype.card n : ℝ) + 1) := .rfl

section SeqComplexity
variable {A : Matrix m n ℝ} {b : m → ℝ} {c xStar sStar : n → ℝ} {yStar : m → ℝ}

private lemma recoversOptBasis_of_fin_term [DecidableEq m] {x s : n → ℝ} {y : m → ℝ} {v0 β : ℝ}
    {v : n → ℝ} (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 3)
    (hzone : IsFinTermZone x s xStar sStar v0 v β) :
    RecoversOptBasis A b c xStar sStar x s yStar := by
  intro a ha B hB e
  obtain ⟨hBeq, hrec⟩ := finite_termination_of_indicator hopt hfeas hβ0 hβ1 hzone.1 hzone.2 ha hB
  obtain ⟨_, ⟨hcX, hcS, hcY⟩, hpd⟩ := hrec e
  exact ⟨hBeq, hcX, hcS, hcY, hpd⟩

private lemma acptfm_to_decayPCStep {x s x' s' : n → ℝ} {y y' : m → ℝ} {v0 v0' r : ℝ}
    {v v' : n → ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hstep : IsACPTFMStep A b c r x s y v0 v x' s' y' v0' v') :
    IsDecayPCStep A b c r (r / (2 + r)) (acptfmGamma (Fintype.card n) r)
      (Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r)))
      x s y v0 v x' s' y' v0' v' := by
  rw [isACPTFMStep_def] at hstep
  rcases hstep with ⟨hfeas, hpred | hcorr⟩
  · refine ⟨hfeas, Or.inl ?_⟩
    rcases hpred with ⟨hδ, α, dx, ds, dy, hα, hutd, hx', hs', hy', hv0', hv', hf', hbr⟩
    refine ⟨hδ, hf', ?_, ?_⟩
    · rcases hbr with hhit | ⟨hall, _⟩
      · exact hhit.le
      · have h := (hall α ⟨hα.1.le, hα.2⟩).2; rw [← hx', ← hs', ← hv0', ← hv'] at h; exact h.le
    · rcases hbr with hhit | ⟨_, hmu_dec⟩
      · rw [hv0', hv']
        exact acptfm_global_decay hfeas hutd hr0 hr1 hδ hα
          (by rwa [hx', hs', hy', hv0', hv'] at hf') (by rwa [← hx', ← hs', ← hv0', ← hv'])
      · exact hmu_dec
  · rcases hcorr with ⟨hδ, hv0', hv', _, _, _, _, _, _, _, _, _, hf', hdec⟩
    exact ⟨hfeas, Or.inr ⟨hδ, hv0', hv', hf', hdec⟩⟩

private lemma ptfm2_to_decayPCStep {x s x' s' : n → ℝ} {y y' : m → ℝ} {v0 v0' r : ℝ}
    {v v' : n → ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hstep : IsPTFM2Step A b c r x s y v0 v x' s' y' v0' v') :
    IsDecayPCStep A b c r (r / (2 + r)) (ptfm2Gamma (Fintype.card n) r)
      (Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r)))
      x s y v0 v x' s' y' v0' v' := by
  rw [isPTFM2Step_def] at hstep
  rcases hstep with ⟨hfeas, hpred | hcorr⟩
  · refine ⟨hfeas, Or.inl ?_⟩
    rcases hpred with ⟨hδ, α, dx1, ds1, dx2, ds2, dy1, dy2, hα, hutd1, hutd2, hx', hs', hy',
      hv0', hv', hf', hbr⟩
    refine ⟨hδ, hf', ?_, ?_⟩
    · rcases hbr with hhit | ⟨hall, _⟩
      · exact hhit.le
      · have h := (hall α ⟨hα.1.le, hα.2⟩).2; rw [← hx', ← hs', ← hv0', ← hv'] at h; exact h.le
    · rcases hbr with hhit | ⟨_, hmu_dec⟩
      · rw [hv0', hv']
        exact ptfm2_global_decay hfeas hutd1 hutd2 hr0 hr1 hδ hα
          (by rwa [hx', hs', hy', hv0', hv'] at hf') (by rwa [← hx', ← hs', ← hv0', ← hv'])
      · exact hmu_dec
  · rcases hcorr with ⟨hδ, hv0', hv', _, _, _, _, _, _, _, _, _, hf', hdec⟩
    exact ⟨hfeas, Or.inr ⟨hδ, hv0', hv', hf', hdec⟩⟩

variable [Nonempty n]
variable {xSeq sSeq : ℕ → n → ℝ} {ySeq : ℕ → m → ℝ} {v0Seq : ℕ → ℝ} {vSeq : ℕ → n → ℝ}

private lemma seq_fin_term_of_steps [Nonempty m] {r β γ Δψ : ℝ}
    (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar) (hmn : Fintype.card m < Fintype.card n)
    (hr1 : r < 1) (hβ1 : β < 1 / 3) (hγ : 0 < γ) (hΔ : 0 < Δψ)
    (h0 : IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0))
    (hv0_0 : v0Seq 0 = initV0 (xSeq 0) (sSeq 0)) (hv_0 : vSeq 0 = initV (xSeq 0) (sSeq 0))
    (hfeas_seq : ∀ k, IsFeasibleTargetPair A b c (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k))
    (hstep : ∀ k, (proxDelta (xSeq k) (sSeq k) (v0Seq k) (vSeq k) ≤ β ∧
        funcProxPsi (xSeq (k + 1)) (sSeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1)) ≤
          Conic.nesterovOmegaStar r ∧
        targetMuStar (v0Seq (k + 1)) (vSeq (k + 1)) ≤ targetMuStar (v0Seq k) (vSeq k) / (1 + γ)) ∨
      (0 < proxDelta (xSeq k) (sSeq k) (v0Seq k) (vSeq k) ∧ v0Seq (k + 1) = v0Seq k ∧
        vSeq (k + 1) = vSeq k ∧ funcProxPsi (xSeq (k + 1)) (sSeq (k + 1)) (v0Seq k) (vSeq k) ≤
          funcProxPsi (xSeq k) (sSeq k) (v0Seq k) (vSeq k) - Δψ)) :
    ∃ k : ℕ, (k : ℝ) ≤ (1 + Conic.nesterovOmegaStar r / Δψ) * (((1 + γ) / γ) *
        (1 + max 0 (Real.log (initComplexityRatio (xSeq 0) (sSeq 0) xStar sStar))) + 1) ∧
      proxDelta (xSeq k) (sSeq k) (v0Seq k) (vSeq k) ≤ β ∧ targetMuStar (v0Seq k) (vSeq k) <
        (1 - β) * optPiStar xStar sStar / ((Fintype.card n : ℝ) + 1) := by
  classical
  let δ j := proxDelta (xSeq j) (sSeq j) (v0Seq j) (vSeq j)
  let ψ j := funcProxPsi (xSeq j) (sSeq j) (v0Seq j) (vSeq j)
  let μ j := targetMuStar (v0Seq j) (vSeq j); let ω := Conic.nesterovOmegaStar r
  let μT := (1 - β) * optPiStar xStar sStar / ((Fintype.card n : ℝ) + 1)
  let R₀ := initComplexityRatio (xSeq 0) (sSeq 0) xStar sStar
  let Bnd := (1 + ω / Δψ) * (((1 + γ) / γ) * (1 + max 0 (Real.log R₀)) + 1)
  have hω : 0 ≤ ω := Conic.nesterovOmegaStar_nonneg hr1
  suffices hex : ∃ k ∈ Finset.range (Nat.floor Bnd + 1), δ k ≤ β ∧ μ k < μT from
    let ⟨k, hk, hδk, hmuk⟩ := hex; ⟨k, (Nat.cast_le.mpr (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hk))).trans (Nat.floor_le (by positivity)), hδk, hmuk⟩
  by_contra hnone; push Not at hnone
  let K := Nat.floor Bnd; let isPred j := δ j ≤ β ∧ ψ (j + 1) ≤ ω ∧ μ (j + 1) ≤ μ j / (1 + γ)
  have hcorr : ∀ j, ¬ isPred j → μ (j + 1) = μ j ∧ ψ (j + 1) ≤ ψ j - Δψ := fun j hj ↦
    (hstep j).elim (fun hp ↦ (hj hp).elim) fun ⟨_, hv0', hv', hψ⟩ ↦
      ⟨by dsimp [μ]; rw [hv0', hv'], by dsimp [ψ]; rwa [hv0', hv']⟩
  have hpot : ∀ t : ℕ, (t : ℝ) * Δψ + ψ t ≤
      (Δψ + ω) * (((Finset.range t).filter isPred).card : ℝ) := fun t ↦ by
    induction t with
    | zero => simp [ψ, hv0_0, hv_0, funcProxPsi_init h0.x_pos h0.s_pos]
    | succ t ih =>
      rw [Finset.range_add_one, Finset.filter_insert]; split_ifs with ht
      · rw [Finset.card_insert_of_notMem (by simp)]; push_cast
        linarith [ht.2.1, funcProxPsi_nonneg (hfeas_seq t).residualVec_pos]
      · push_cast; linarith [(hcorr t ht).2]
  let P := (Finset.range (K + 1)).filter isPred
  have hδ0 : δ 0 = 0 := by dsimp [δ]; rw [hv0_0, hv_0, proxDelta_init]
  have hP_ne : P.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos K),
    (hstep 0).elim id fun ⟨h0p, _⟩ ↦ (lt_irrefl (0 : ℝ) (hδ0 ▸ h0p)).elim⟩⟩
  let jMax := P.max' hP_ne; have hjMax_mem := Finset.max'_mem P hP_ne
  have hμ_ge := hnone jMax (Finset.mem_filter.mp hjMax_mem).1 (Finset.mem_filter.mp hjMax_mem).2.1
  have hμ_step : ∀ t, μ t * (1 + γ) ^ ((Finset.range t).filter isPred).card ≤ μ 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.range_add_one, Finset.filter_insert]; split_ifs with ht
      · rw [Finset.card_insert_of_notMem (by simp), pow_succ', ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith)).mp ht.2.2)
          (by positivity)).trans ih
      · rwa [(hcorr t ht).1]
  have hcard_le : P.card - 1 ≤ ((Finset.range jMax).filter isPred).card := by
    have hsub : P ⊆ insert jMax ((Finset.range jMax).filter isPred) := fun t ht ↦
      (eq_or_lt_of_le (Finset.le_max' P t ht)).elim (fun heq ↦ heq ▸ Finset.mem_insert_self ..)
        fun hlt ↦ Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp ht).2⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le ..); omega
  have hpi := hopt.optPiStar_pos hmn; have h1β : 0 < 1 - β := by linarith
  have hσ0 := initSigma_pos h0.x_pos h0.s_pos; have h1γ : 0 < 1 + γ := by linarith
  have hR0 : 0 < R₀ := by
    rw [show R₀ = _ from initComplexityRatio_def .., ← optPiStar_def]
    exact div_pos (sq_pos_of_pos (lt_of_lt_of_le hσ0 (le_add_of_nonneg_left
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (h0.s_pos i).le (h0.x_pos i).le)))) (mul_pos hpi hσ0)
  have hpow_le : (1 + γ) ^ (P.card - 1) ≤ (1 / (1 - β)) * R₀ := by
    have hμ0 : μ 0 / μT = (1 / (1 - β)) * R₀ := by
      dsimp [μ, μT, R₀]; rw [hv0_0, hv_0, targetMuStar_init, initComplexityRatio_def, optPiStar_def]
      field_simp [(by positivity : (Fintype.card n : ℝ) + 1 ≠ 0), h1β.ne',
        (optPiStar_def xStar sStar ▸ hpi).ne', hσ0.ne']
    rw [← hμ0, le_div_iff₀ (div_pos (mul_pos h1β hpi) (by positivity)), mul_comm]
    exact (mul_le_mul_of_nonneg_right hμ_ge (by positivity)).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) hcard_le)
      (targetMuStar_pos (hfeas_seq jMax).isParabolicTarget).le).trans (hμ_step jMax))
  have hlog_β : Real.log (1 / (1 - β)) < 1 := (Real.log_lt_iff_lt_exp (div_pos zero_lt_one h1β)).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0),
      show 1 / (1 - β) < 2 by rw [div_lt_iff₀ h1β]; linarith])
  have hlog_γ : γ / (1 + γ) ≤ Real.log (1 + γ) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1γ)
    rw [Real.log_inv, show (1 + γ)⁻¹ - 1 = -(γ / (1 + γ)) by field_simp [h1γ.ne']; ring] at h
    linarith
  have hP_lt : (P.card : ℝ) < ((1 + γ) / γ) * (1 + max 0 (Real.log R₀)) + 1 := by
    have hle := Real.log_le_log (pow_pos h1γ _) hpow_le
    rw [Real.log_pow, Real.log_mul (div_pos zero_lt_one h1β).ne' hR0.ne'] at hle
    have h2 : ((P.card - 1 : ℕ) : ℝ) * (γ / (1 + γ)) < 1 + max 0 (Real.log R₀) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_γ (Nat.cast_nonneg _))
        (by linarith [le_max_right 0 (Real.log R₀)])
    linarith [Nat.cast_pred (R := ℝ) (Finset.card_pos.mpr hP_ne),
      lt_of_eq_of_lt (show ((P.card - 1 : ℕ) : ℝ) = ((1 + γ) / γ) * (((P.card - 1 : ℕ) : ℝ) *
          (γ / (1 + γ))) by field_simp [hγ.ne', h1γ.ne'])
        (mul_lt_mul_of_pos_left h2 (div_pos h1γ hγ))]
  have hK1 : ((K : ℝ) + 1) * Δψ + ψ (K + 1) ≤ (Δψ + ω) * (P.card : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hpot (K + 1)
  linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one Bnd) hΔ,
    show Bnd * Δψ = (Δψ + ω) * (((1 + γ) / γ) * (1 + max 0 (Real.log R₀)) + 1) by
      dsimp [Bnd]; field_simp [hΔ.ne'],
    mul_lt_mul_of_pos_left hP_lt (by linarith : 0 < Δψ + ω),
    funcProxPsi_nonneg (hfeas_seq (K + 1)).residualVec_pos]

/-- General finite-termination complexity theorem for any sequence satisfying `IsDecayPCStep`. -/
theorem exists_finite_termination_of_decayPCSeq [DecidableEq m] [Nonempty m] {r β γ Δψ : ℝ}
    (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar) (hmn : Fintype.card m < Fintype.card n)
    (hr1 : r < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 3) (hγ : 0 < γ) (hΔ : 0 < Δψ)
    (h0 : IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0))
    (hv0_0 : v0Seq 0 = initV0 (xSeq 0) (sSeq 0)) (hv_0 : vSeq 0 = initV (xSeq 0) (sSeq 0))
    (hseq : ∀ k, IsDecayPCStep A b c r β γ Δψ (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k)
      (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1))) :
    ∃ k : ℕ, (k : ℝ) ≤ (1 + Conic.nesterovOmegaStar r / Δψ) * (((1 + γ) / γ) *
        (1 + max 0 (Real.log (initComplexityRatio (xSeq 0) (sSeq 0) xStar sStar))) + 1) ∧
      IsFinTermZone (xSeq k) (sSeq k) xStar sStar (v0Seq k) (vSeq k) β ∧
      RecoversOptBasis A b c xStar sStar (xSeq k) (sSeq k) yStar := by
  obtain ⟨k, hk_le, hδk, hmuk⟩ := seq_fin_term_of_steps hopt hmn hr1 hβ1 hγ hΔ h0 hv0_0 hv_0
    (fun k ↦ (hseq k).1) fun k ↦ (hseq k).2.imp (fun ⟨hδ, _, hψ, hμ⟩ ↦ ⟨hδ, hψ, hμ⟩)
      fun ⟨hδ, hv0', hv', _, hψ⟩ ↦ ⟨lt_of_le_of_lt hβ0 hδ, hv0', hv', hψ⟩
  exact ⟨k, hk_le, ⟨hδk, hmuk⟩,
    recoversOptBasis_of_fin_term hopt (hseq k).1 hβ0 hβ1 ⟨hδk, hmuk⟩⟩

/-- Ray-contraction trajectory `(τ k * v0Seq 0, τ k • vSeq 0)` along any `IsTPTFMSeq`. -/
theorem IsTPTFMSeq.exists_tau_and_lt {r : ℝ} {βSeq : ℕ → ℝ}
    (hseq : IsTPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq βSeq) :
    ∃ τ : ℕ → ℝ, τ 0 = 1 ∧ Antitone τ ∧
      (∀ k, 0 < τ k ∧ τ k ≤ 1 ∧ v0Seq k = τ k * v0Seq 0 ∧ vSeq k = τ k • vSeq 0) ∧
      (∀ k, 1 ≤ k → τ k < 1 ∧ v0Seq k < v0Seq 0) := by
  rw [isTPTFMSeq_def] at hseq; obtain ⟨h0, hv0_0, hv_0, hsteps⟩ := hseq
  have hv0_pos : 0 < v0Seq 0 :=
    hv0_0 ▸ pos_of_isParabolicTarget (isFeasibleTargetPair_init h0).isParabolicTarget
  let τ : ℕ → ℝ := fun k ↦ v0Seq k / v0Seq 0
  have hstep : ∀ k, (∃ α, (0 < α ∧ α < 1) ∧ τ (k + 1) = (1 - α) * τ k ∧
        vSeq (k + 1) = (1 - α) • vSeq k) ∨
      (k ≠ 0 ∧ τ (k + 1) = τ k ∧ vSeq (k + 1) = vSeq k) := fun k ↦ by
    have hsk := hsteps k; rw [isTPTFMStep_def] at hsk
    rcases hsk with ⟨_, hβ0, _, ⟨_, α, _, _, _, hα, _, _, _, _, hv0_s, hv_s, _, _⟩ |
      ⟨hδ, hv0_s, hv_s, _⟩⟩
    · exact Or.inl ⟨α, hα, by dsimp [τ]; rw [hv0_s]; ring, hv_s⟩
    · exact Or.inr ⟨fun hk0 ↦ by subst hk0; rw [hv0_0, hv_0, proxDelta_init] at hδ; linarith,
        by dsimp [τ]; rw [hv0_s], hv_s⟩
  have hmain : ∀ k, (0 < τ k ∧ τ k ≤ 1 ∧ v0Seq k = τ k * v0Seq 0 ∧ vSeq k = τ k • vSeq 0) ∧
      (k ≠ 0 → τ k < 1) := fun k ↦ by
    induction k with
    | zero =>
      have hτ0 : τ 0 = 1 := div_self hv0_pos.ne'
      exact ⟨⟨hτ0 ▸ zero_lt_one, hτ0.le, by rw [hτ0, one_mul], by rw [hτ0, one_smul]⟩, by simp⟩
    | succ k ih =>
      obtain ⟨⟨hτk_pos, hτk_le1, _, hv_k⟩, hτk_lt1⟩ := ih
      rcases hstep k with ⟨α, hα, hτ_eq, hv_s⟩ | ⟨hk_ne, hτ_eq, hv_s⟩
      · exact ⟨⟨hτ_eq ▸ mul_pos (sub_pos.mpr hα.2) hτk_pos, by nlinarith [hα.1],
          (div_mul_cancel₀ _ hv0_pos.ne').symm, by rw [hv_s, hv_k, ← mul_smul, ← hτ_eq]⟩,
          fun _ ↦ by nlinarith [hα.1]⟩
      · exact ⟨⟨hτ_eq ▸ hτk_pos, hτ_eq ▸ hτk_le1, (div_mul_cancel₀ _ hv0_pos.ne').symm,
          hτ_eq ▸ hv_s.trans hv_k⟩, fun _ ↦ hτ_eq ▸ hτk_lt1 hk_ne⟩
  refine ⟨τ, div_self hv0_pos.ne', antitone_nat_of_succ_le fun k ↦ ?_, fun k ↦ (hmain k).1,
    fun k hk ↦ ⟨(hmain k).2 (Nat.pos_iff_ne_zero.mp hk), ?_⟩⟩
  · exact (hstep k).elim (fun ⟨α, hα, hτ_eq, _⟩ ↦ by nlinarith [hα.1, (hmain k).1.1])
      fun ⟨_, hτ_eq, _⟩ ↦ hτ_eq.le
  · rw [(hmain k).1.2.2.1]; nlinarith [(hmain k).2 (Nat.pos_iff_ne_zero.mp hk)]

private lemma one_add_div_gamma_le_eight {N : ℕ} {r γ : ℝ} (hN : 2 ≤ N) (hr0 : 0 < r)
    (hγ_le : γ ≤ 1 / 3) (hγ_ge : Real.sqrt r / (4 * Real.sqrt ((N : ℝ) + 2)) ≤ γ) :
    (1 + γ) / γ ≤ (8 / Real.sqrt r) * Real.sqrt (N : ℝ) := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsN2 : 0 < Real.sqrt ((N : ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
  have h1 : (1 + γ) / γ ≤ (4 / 3 : ℝ) / (Real.sqrt r / (4 * Real.sqrt ((N : ℝ) + 2))) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) hγ_ge
  have h2 : (4 / 3 : ℝ) / (Real.sqrt r / (4 * Real.sqrt ((N : ℝ) + 2))) =
      (16 / 3 : ℝ) * Real.sqrt ((N : ℝ) + 2) / Real.sqrt r := by field_simp [hsr.ne']; ring
  have hsq : ((16 / 3 : ℝ) * Real.sqrt ((N : ℝ) + 2)) ^ 2 ≤ (8 * Real.sqrt (N : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; nlinarith
  have h3 := le_of_sq_le_sq hsq (by positivity)
  exact (h1.trans_eq h2).trans ((div_le_div_of_nonneg_right h3 hsr.le).trans_eq (by ring))

private lemma exactComplexityBound_of_gamma_le {k : ℕ} {r Δψ cFactor γ : ℝ}
    {x0 s0 xStar sStar : n → ℝ}
    (hr1 : r < 1) (hΔ : 0 < Δψ) (hγ : (1 + γ) / γ ≤ cFactor * Real.sqrt (Fintype.card n))
    (hk : (k : ℝ) ≤ (1 + Conic.nesterovOmegaStar r / Δψ) * (((1 + γ) / γ) *
      (1 + max 0 (Real.log (initComplexityRatio x0 s0 xStar sStar))) + 1)) :
    (k : ℝ) ≤ exactComplexityBound r Δψ cFactor x0 s0 xStar sStar := by
  have hω : 0 ≤ Conic.nesterovOmegaStar r := Conic.nesterovOmegaStar_nonneg hr1
  have hL : 0 ≤ 1 + max 0 (Real.log (initComplexityRatio x0 s0 xStar sStar)) := by
    linarith [le_max_left (0 : ℝ) (Real.log (initComplexityRatio x0 s0 xStar sStar))]
  rw [exactComplexityBound_def]
  exact hk.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hγ hL) le_rfl) (by positivity))

private lemma acptfm_gamma_le_third (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    acptfmGamma N r ≤ 1 / 3 := by
  let β := r / (2 + r)
  have h1β : 0 < 1 - β := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have htn : (4 : ℝ) ≤ acptfmTildeNr N β := by
    rw [acptfmTildeNr_def, acptfmNr_def]
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) N) h1β.le, Nat.cast_nonneg (α := ℝ) N]
  have hsq : (2 : ℝ) ≤ Real.sqrt (acptfmTildeNr N β / r) :=
    Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hr0]; nlinarith)
  rw [acptfmGamma_def]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma ptfm2_gamma_le_third (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ptfm2Gamma N r ≤ 1 / 3 := by
  let β := r / (2 + r); have hβ0 : 0 ≤ β := div_nonneg hr0.le (by linarith)
  have hβ1 : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hbar4 : (4 : ℝ) ≤ ptfm2BarNr N β := by
    rw [ptfm2BarNr_eq_acptfmNr _ hβ0 hβ1, acptfmNr_def]
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) N) h1β.le]
  have hsb : 2 ≤ Real.sqrt (ptfm2BarNr N β) := Real.le_sqrt_of_sq_le (by linarith)
  have hk2 : 1 ≤ ptfm2Kappa2 r β := by
    rw [ptfm2Kappa2_def]; linarith [Real.rpow_nonneg (div_nonneg hr0.le (by linarith) :
      0 ≤ r / (2 * (1 - β))) (1 / 3 : ℝ)]
  have hk1_le : ptfm2Kappa1 r β ≤ 1 := by
    rw [ptfm2Kappa1_def]
    have hsr1 : Real.sqrt (1 - β) ≤ 1 := (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
    have harg : (r / 2) * Real.sqrt (1 - β) ≤ 1 := by nlinarith [Real.sqrt_nonneg (1 - β)]
    exact (Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) harg
      (by norm_num)).trans_eq (Real.one_rpow _)
  have hk1_pos : 0 < ptfm2Kappa1 r β := by
    rw [ptfm2Kappa1_def]; exact Real.rpow_pos_of_pos (mul_pos (by positivity)
      (Real.sqrt_pos.mpr h1β)) _
  have hden_ge : 3 * ptfm2Kappa1 r β ≤
      Real.sqrt (ptfm2BarNr N β) * ptfm2Kappa2 r β + ptfm2Kappa1 r β := by nlinarith
  have hden_pos : 0 < Real.sqrt (ptfm2BarNr N β) * ptfm2Kappa2 r β + ptfm2Kappa1 r β := by linarith
  rw [ptfm2Gamma_def, div_le_iff₀ hden_pos]; linarith

private lemma cor_complex_of_std_decay [DecidableEq m] [Nonempty m] {r γ cFactor : ℝ}
    (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar) (hmn : Fintype.card m < Fintype.card n)
    (hr0 : 0 < r) (hr1 : r < 1) (hγ : 0 < γ)
    (hγ_bnd : (1 + γ) / γ ≤ cFactor * Real.sqrt (Fintype.card n))
    (h0 : IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0))
    (hv0_0 : v0Seq 0 = initV0 (xSeq 0) (sSeq 0)) (hv_0 : vSeq 0 = initV (xSeq 0) (sSeq 0))
    (hsteps : ∀ k, IsDecayPCStep A b c r (r / (2 + r)) γ
      (Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r)))
      (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k)
      (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1))) :
    let Δψ := Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r))
    ∃ k : ℕ, (k : ℝ) ≤ exactComplexityBound r Δψ cFactor (xSeq 0) (sSeq 0) xStar sStar ∧
      IsFinTermZone (xSeq k) (sSeq k) xStar sStar (v0Seq k) (vSeq k) (r / (2 + r)) ∧
      RecoversOptBasis A b c xStar sStar (xSeq k) (sSeq k) yStar := by
  intro Δψ
  have hβ0 : 0 ≤ r / (2 + r) := div_nonneg hr0.le (by linarith)
  have hβ1 : r / (2 + r) < 1 / 3 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hrad : 0 < Real.sqrt (1 + cPlus r / cMinus r) :=
    Real.sqrt_pos.mpr (by linarith [div_pos (cPlus_pos hr1) (cMinus_pos r)])
  have hΔ : 0 < Δψ := Conic.nesterovOmega_pos (div_pos (div_pos hr0 (by linarith)) hrad)
  obtain ⟨k, hk_le, hterm, hrec⟩ := exists_finite_termination_of_decayPCSeq hopt hmn hr1 hβ0 hβ1
    hγ hΔ h0 hv0_0 hv_0 hsteps
  exact ⟨k, exactComplexityBound_of_gamma_le hr1 hΔ hγ_bnd hk_le, hterm, hrec⟩

/-- Polynomial-time exact finite-termination complexity for `TPTFM`. -/
theorem cor_complex_tptfm [DecidableEq m] [Nonempty m] {r βMin : ℝ} {βSeq : ℕ → ℝ}
    (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar) (hmn : Fintype.card m < Fintype.card n)
    (hr0 : 0 < r) (hr1 : r < 1) (hβMin_pos : 0 < βMin) (hβSeq : ∀ k, βMin ≤ βSeq k)
    (hseq : IsTPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq βSeq) :
    let Δψ := Conic.nesterovOmega (βMin / Real.sqrt (1 + cPlus r / cMinus r))
    ∃ k : ℕ, (k : ℝ) ≤ exactComplexityBound r Δψ (8 / Real.sqrt r)
        (xSeq 0) (sSeq 0) xStar sStar ∧
      IsFinTermZone (xSeq k) (sSeq k) xStar sStar (v0Seq k) (vSeq k) (r / (2 + r)) ∧
      RecoversOptBasis A b c xStar sStar (xSeq k) (sSeq k) yStar := by
  intro Δψ; rw [isTPTFMSeq_def] at hseq; obtain ⟨h0, hv0_0, hv_0, hsteps⟩ := hseq
  let β := r / (2 + r); let γ := tptfmGamma (Fintype.card n) r
  have hβ0 : 0 ≤ β := div_nonneg hr0.le (by linarith)
  have hβ1 : β < 1 / 3 := by dsimp [β]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hγ : 0 < γ := tptfmGamma_pos (Fintype.card n) hr0
  have hrad_pos : 0 < Real.sqrt (1 + cPlus r / cMinus r) :=
    Real.sqrt_pos.mpr (by linarith [div_pos (cPlus_pos hr1) (cMinus_pos r)])
  have hΔ : 0 < Δψ := Conic.nesterovOmega_pos (div_pos hβMin_pos hrad_pos)
  have hfeas_seq : ∀ k,
      IsFeasibleTargetPair A b c (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k) := fun k ↦ by
    have hsk := hsteps k; rw [isTPTFMStep_def] at hsk; exact hsk.1
  obtain ⟨k, hk_le, hδk, hmuk⟩ := seq_fin_term_of_steps hopt hmn hr1 hβ1 hγ hΔ h0 hv0_0 hv_0
    hfeas_seq fun k ↦ by
      have hsk := hsteps k; rw [isTPTFMStep_def] at hsk
      rcases hsk with ⟨hfeas, hβk0, hβk, ⟨hδ, α, dx, ds, dy, hα, hutd, hx', hs', hy', hv0', hv',
          hf', hbr⟩ | ⟨hδ, hv0', hv', _, _, _, _, _, _, _, _, _, _, _, hdec⟩⟩
      · refine Or.inl ⟨hδ.trans hβk, hbr.elim (fun hhit ↦ ⟨hhit.le, ?_⟩) fun ⟨hall, hmu_dec⟩ ↦
          ⟨by have h := (hall α ⟨hα.1.le, hα.2⟩).2
              rw [← hx', ← hs', ← hv0', ← hv'] at h; exact h.le,
            hmu_dec⟩⟩
        rw [hv0', hv']; exact tptfm_global_decay hfeas hutd hβk0 hβk hδ hr0 hr1 hα
          (by rwa [hx', hs', hy', hv0', hv'] at hf') (by rwa [← hx', ← hs', ← hv0', ← hv'])
      · have hβk_pos : 0 < βSeq k := lt_of_lt_of_le hβMin_pos (hβSeq k)
        exact Or.inr ⟨lt_trans hβk_pos hδ, hv0', hv', by
          linarith [hdec hβk_pos, Conic.nesterovOmega_mono (div_nonneg hβMin_pos.le hrad_pos.le)
            (div_le_div_of_nonneg_right (hβSeq k) hrad_pos.le)]⟩
  have hN2 : 2 ≤ Fintype.card n := lt_of_le_of_lt Fintype.card_pos hmn
  have hγ_bnd := one_add_div_gamma_le_eight hN2 hr0 (tptfmGamma_le_third (Fintype.card n) r)
    (sqrt_div_le_tptfmGamma (Fintype.card n) hr0 hr1)
  exact ⟨k, exactComplexityBound_of_gamma_le hr1 hΔ hγ_bnd hk_le, ⟨hδk, hmuk⟩,
    recoversOptBasis_of_fin_term hopt (hfeas_seq k) hβ0 hβ1 ⟨hδk, hmuk⟩⟩

/-- Polynomial-time exact finite-termination complexity for `ACPTFM`. -/
theorem cor_complex_acptfm [DecidableEq m] [Nonempty m] {r : ℝ}
    (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar) (hmn : Fintype.card m < Fintype.card n)
    (hr0 : 0 < r) (hr1 : r < 1) (hseq : IsACPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq) :
    let Δψ := Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r))
    ∃ k : ℕ, (k : ℝ) ≤ exactComplexityBound r Δψ (8 / Real.sqrt r)
        (xSeq 0) (sSeq 0) xStar sStar ∧
      IsFinTermZone (xSeq k) (sSeq k) xStar sStar (v0Seq k) (vSeq k) (r / (2 + r)) ∧
      RecoversOptBasis A b c xStar sStar (xSeq k) (sSeq k) yStar := by
  rw [isACPTFMSeq_def] at hseq; obtain ⟨h0, hv0_0, hv_0, hsteps⟩ := hseq
  have hγ_ge : Real.sqrt r / (4 * Real.sqrt ((Fintype.card n : ℝ) + 2)) ≤
      acptfmGamma (Fintype.card n) r :=
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))).trans
      (sqrt_div_le_acptfmGamma (Fintype.card n) hr0 hr1)
  have hγ_bnd := one_add_div_gamma_le_eight (lt_of_le_of_lt Fintype.card_pos hmn) hr0
    (acptfm_gamma_le_third (Fintype.card n) hr0 hr1) hγ_ge
  exact cor_complex_of_std_decay hopt hmn hr0 hr1 (acptfmGamma_pos (Fintype.card n) r) hγ_bnd
    h0 hv0_0 hv_0 fun k ↦ acptfm_to_decayPCStep hr0 hr1 (hsteps k)

/-- Polynomial-time exact finite-termination complexity for `PTFM2`. -/
theorem cor_complex_ptfm2 [DecidableEq m] [Nonempty m] {r : ℝ}
    (hopt : IsUniqueStrictCompOpt A b c xStar sStar yStar) (hmn : Fintype.card m < Fintype.card n)
    (hr0 : 0 < r) (hr1 : r < 1) (hseq : IsPTFM2Seq A b c r xSeq sSeq ySeq v0Seq vSeq) :
    let Δψ := Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r))
    ∃ k : ℕ, (k : ℝ) ≤ exactComplexityBound r Δψ (16 / r ^ (1 / 3 : ℝ))
        (xSeq 0) (sSeq 0) xStar sStar ∧
      IsFinTermZone (xSeq k) (sSeq k) xStar sStar (v0Seq k) (vSeq k) (r / (2 + r)) ∧
      RecoversOptBasis A b c xStar sStar (xSeq k) (sSeq k) yStar := by
  rw [isPTFM2Seq_def] at hseq; obtain ⟨h0, hv0_0, hv_0, hsteps⟩ := hseq
  let γ := ptfm2Gamma (Fintype.card n) r
  have hγ_le := ptfm2_gamma_le_third (Fintype.card n) hr0 hr1
  have hγ_ge := rpow_div_le_ptfm2Gamma (Fintype.card n) hr0 hr1
  have hrp : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hN1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hγ_bnd : (1 + γ) / γ ≤ (16 / r ^ (1 / 3 : ℝ)) * Real.sqrt (Fintype.card n) := by
    have h1 : (1 + γ) / γ ≤ (4 / 3 : ℝ) /
        (r ^ (1 / 3 : ℝ) / (8 * Real.sqrt ((Fintype.card n : ℝ) + 1))) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hγ_ge
    have h2 : (4 / 3 : ℝ) / (r ^ (1 / 3 : ℝ) / (8 * Real.sqrt ((Fintype.card n : ℝ) + 1))) =
        (32 / 3 : ℝ) * Real.sqrt ((Fintype.card n : ℝ) + 1) / r ^ (1 / 3 : ℝ) := by
      field_simp [hrp.ne']; ring
    have hsq : ((32 / 3 : ℝ) * Real.sqrt ((Fintype.card n : ℝ) + 1)) ^ 2 ≤
        (16 * Real.sqrt (Fintype.card n)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; nlinarith
    have h3 := le_of_sq_le_sq hsq (by positivity)
    exact (h1.trans_eq h2).trans ((div_le_div_of_nonneg_right h3 hrp.le).trans_eq (by ring))
  exact cor_complex_of_std_decay hopt hmn hr0 hr1 (ptfm2Gamma_pos (Fintype.card n) hr0 hr1)
    hγ_bnd h0 hv0_0 hv_0 fun k ↦ ptfm2_to_decayPCStep hr0 hr1 (hsteps k)
end SeqComplexity
end ComplexityEngine

/-- Trajectory-level local convergence of `IsTPTFMSeq` at any boundary-hit
predictor step `nStep ≥ 1` inside `4 * basisKappaOp A * v0Seq 0 ≤ piStar xStar sStar`. -/
theorem IsTPTFMSeq.local_quad_decay {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ}
    {c xStar sStar : m ⊕ k → ℝ} {yStar : m → ℝ} {r : ℝ} {xSeq sSeq : ℕ → m ⊕ k → ℝ}
    {ySeq : ℕ → m → ℝ} {v0Seq : ℕ → ℝ} {vSeq : ℕ → m ⊕ k → ℝ} {βSeq : ℕ → ℝ} {nStep : ℕ}
    (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hseq : IsTPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq βSeq)
    (hnbhd : 4 * basisKappaOp A * v0Seq 0 ≤ piStar xStar sStar) (hr0 : 0 < r) (hr1 : r < 1)
    (hn : 1 ≤ nStep)
    (hδ : proxDelta (xSeq nStep) (sSeq nStep) (v0Seq nStep) (vSeq nStep) ≤ βSeq nStep)
    (hpsi : funcProxPsi (xSeq (nStep + 1)) (sSeq (nStep + 1)) (v0Seq (nStep + 1))
      (vSeq (nStep + 1)) = Conic.nesterovOmegaStar r) :
    v0Seq (nStep + 1) ≤ (1 / r) * (βSeq nStep / (1 - βSeq nStep) +
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0Seq nStep / (v0Seq 0 - v0Seq nStep)) *
        v0Seq nStep := by
  obtain ⟨τ, _, _, htau, hlt_all⟩ := hseq.exists_tau_and_lt
  obtain ⟨hτ0, hτ1, hv0_eq, hv_eq⟩ := htau nStep
  have hw0 : IsParabolicTarget (v0Seq 0) (vSeq 0) :=
    hseq.2.1 ▸ hseq.2.2.1 ▸ (isFeasibleTargetPair_init hseq.1).isParabolicTarget
  have hsk := hseq.2.2.2 nStep; rw [isTPTFMStep_def] at hsk
  rcases hsk with ⟨hfeas, hβ0, hβk, hpred | hcorr⟩
  · rcases hpred with ⟨_, α, dx, ds, dy, hα, hutd, hx', hs', hy', hv0', hv', hfeas', _⟩
    rw [hx', hs', hy', hv0', hv'] at hfeas'; rw [hx', hs', hv0', hv'] at hpsi; rw [hv0']
    exact tptfm_local_quad_decay hopt hw0 hfeas hutd hnbhd hv0_eq hv_eq hτ0 hτ1 hβ0 hβk hδ hr0
      hr1 hα hfeas' hpsi (hlt_all nStep hn).2
  · linarith [hcorr.1]

/-! ### 4. Concrete `Fin 1 × Fin 2` Joint Non-Vacuity Witness and `TPTFM` Counterexample -/

section Witness

private def cexA : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
private def cexB : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def cexC : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
private noncomputable def cexXStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
private noncomputable def cexSStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
private def cexYStar : Fin 1 → ℝ := 0
private noncomputable def cexX0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 10 else 9 / 10
private noncomputable def cexS0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
private noncomputable def cexY0 : Fin 1 → ℝ := fun _ ↦ -1

private lemma fin12_counterex_opt :
    IsUniqueStrictCompOpt cexA cexB cexC cexXStar cexSStar cexYStar ∧
      optBasis cexXStar = {0} ∧ optPiStar cexXStar cexSStar = 1 ∧ cexA.HasFullRowRank := by
  have hxF : LinearProgramming.IsPrimalFeasible cexA cexB cexXStar :=
    ⟨by ext i; fin_cases i; simp [cexA, cexB, cexXStar, Matrix.mulVec, dotProduct],
      Fin.forall_fin_two.mpr ⟨by norm_num [cexXStar], by norm_num [cexXStar]⟩⟩
  have hsEq : cexSStar = LinearProgramming.dualSlack cexA cexC cexYStar := by
    ext j; revert j; exact Fin.forall_fin_two.mpr
      ⟨by simp [cexA, cexC, cexSStar, cexYStar, LinearProgramming.dualSlack_apply],
       by simp [cexA, cexC, cexSStar, cexYStar, LinearProgramming.dualSlack_apply]⟩
  have hyF : LinearProgramming.IsDualFeasible cexA cexC cexYStar :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr (Fin.forall_fin_two.mpr
      ⟨by rw [← hsEq]; norm_num [cexSStar], by rw [← hsEq]; norm_num [cexSStar]⟩)
  have hcs : ∀ j, LinearProgramming.dualSlack cexA cexC cexYStar j * cexXStar j = 0 :=
    Fin.forall_fin_two.mpr
      ⟨by rw [← hsEq]; norm_num [cexXStar, cexSStar], by rw [← hsEq]; norm_num [cexXStar, cexSStar]⟩
  have hopt : IsUniqueStrictCompOpt cexA cexB cexC cexXStar cexSStar cexYStar := by
    refine isUniqueStrictCompOpt_iff.mpr ⟨isPrimalDualOptimal_iff.mpr
      ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hxF hyF hcs,
        LinearProgramming.isDualOptimal_of_complementary_slackness hxF hyF hcs, hsEq⟩,
      fun x' s' y' h' ↦ ?_, Fin.forall_fin_two.mpr
        ⟨by norm_num [cexXStar, cexSStar], by norm_num [cexXStar, cexSStar]⟩⟩
    have hx'0 : x' 0 + x' 1 = 1 := by
      simpa [cexA, cexB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun h'.isPrimalOptimal.1.mulVec_eq 0
    have hx'1 : x' 1 ≤ 0 := by
      simpa [cexC, cexXStar, dotProduct, Fin.sum_univ_two] using
        h'.isPrimalOptimal.le_dotProduct hxF
    have hy' : y' = cexYStar := by
      ext i; fin_cases i; exact le_antisymm
        (by simpa [cexA, cexC, cexYStar, Matrix.mulVec, dotProduct] using
          h'.isDualOptimal.isDualFeasible.le 0)
        (by simpa [cexB, cexYStar, dotProduct] using h'.isDualOptimal.dotProduct_le hyF)
    refine ⟨?_, by rw [h'.dualSlack_eq, hy', ← hsEq], hy'⟩
    ext j; revert j; exact Fin.forall_fin_two.mpr
      ⟨by simp [cexXStar]; linarith [h'.primal_nonneg 1],
       by simp [cexXStar]; linarith [h'.primal_nonneg 1]⟩
  have hB : optBasis cexXStar = {0} := by
    ext j; simp only [mem_optBasis_iff, Finset.mem_singleton]; fin_cases j <;> simp [cexXStar]
  have hpi : optPiStar cexXStar cexSStar = 1 := by
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    rw [optPiStar_def, optXStarMin_def, optSStarMin_def]; simp [hB, hc0, cexXStar, cexSStar]
  have hA : cexA.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun v ↦
    ⟨fun j ↦ if j = 0 then v 0 else 0,
      by ext i; fin_cases i; simp [cexA, Matrix.mulVec, dotProduct]⟩
  exact ⟨hopt, hB, hpi, hA⟩

/-- Concrete `Fin 1 × Fin 2` non-vacuity witness jointly satisfying all hypotheses and conclusions
of finite termination and activating inequalities with `β = 1 / 6 ∈ [0, 1 / 3)`. -/
theorem exists_finite_termination_witness_fin1_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c xStar sStar x s : Fin 2 → ℝ)
      (yStar y : Fin 1 → ℝ) (v0 β : ℝ) (v : Fin 2 → ℝ) (B : Finset (Fin 2))
      (e : Fin 1 ≃ {i : Fin 2 // i ∈ B}),
      IsUniqueStrictCompOpt A b c xStar sStar yStar ∧
      IsFeasibleTargetPair A b c x s y v0 v ∧ 0 ≤ β ∧ β < 1 / 3 ∧ proxDelta x s v0 v ≤ β ∧
      targetMuStar v0 v < (1 - β) * optPiStar xStar sStar / ((Fintype.card (Fin 2) : ℝ) + 1) ∧
      IsTrialBasis (Fintype.card (Fin 1)) (primalIndicator x) B ∧
      IsTrialBasis (Fintype.card (Fin 1)) (dualIndicator s) B ∧
      IsTrialBasis (Fintype.card (Fin 1)) (primalDualIndicator x s) B ∧
      B = optBasis xStar ∧ basisCandX A b B e = xStar ∧ basisCandS A c B e = sStar ∧
      basisCandY A c B e = yStar ∧ 1 ≤ awakeIndicatorXS (Fintype.card (Fin 1)) x s B := by
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then (21 / 22 : ℝ) else 1 / 22
  let s : Fin 2 → ℝ := fun j ↦ if j = 0 then (1 / 20 : ℝ) else 21 / 20
  let y : Fin 1 → ℝ := fun _ ↦ -1 / 20; let β : ℝ := 1 / 6; let B : Finset (Fin 2) := {0}
  let e : Fin 1 ≃ {i : Fin 2 // i ∈ B} := ⟨fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩, fun _ ↦ 0,
    fun i ↦ by fin_cases i; rfl, fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.2).symm⟩
  obtain ⟨hopt, _, hpi, _⟩ := fin12_counterex_opt
  have hsFeas : IsStrictPrimalDualFeasible cexA cexB cexC x s y :=
    isStrictPrimalDualFeasible_iff.mpr
      ⟨⟨by ext i; fin_cases i; simp [cexA, cexB, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
           norm_num, fun j ↦ by fin_cases j <;> simp [x]⟩,
        by ext j; fin_cases j <;> (simp [cexA, cexC, s, y, Matrix.mulVec, dotProduct]; norm_num),
        fun j ↦ by fin_cases j <;> simp [s]⟩
  have hfeas := isFeasibleTargetPair_init hsFeas
  have hδ : proxDelta x s (initV0 x s) (initV x s) ≤ β := by rw [proxDelta_init]; norm_num [β]
  have hσ : initSigma x s = 21 / 440 := by
    rw [initSigma_def]; exact le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by norm_num [x, s]))
      ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ by fin_cases j <;> norm_num [x, s])
  have hmu : targetMuStar (initV0 x s) (initV x s) <
      (1 - β) * optPiStar cexXStar cexSStar / ((Fintype.card (Fin 2) : ℝ) + 1) := by
    rw [targetMuStar_init, hσ, hpi]; simp [x, s, β, dotProduct, Fin.sum_univ_two]; norm_num
  have hTB : ∀ a : Fin 2 → ℝ, a 1 ≤ a 0 → IsTrialBasis (Fintype.card (Fin 1)) a B :=
    fun a ha ↦ isTrialBasis_iff.mpr ⟨by simp [B], fun i hi j hj ↦ by
      rcases Finset.mem_singleton.mp hi with rfl; fin_cases j
      exacts [(hj (Finset.mem_singleton_self 0)).elim, ha]⟩
  have hBx := hTB (primalIndicator x) (by norm_num [primalIndicator_apply, x])
  have hBxs := hTB (primalDualIndicator x s) (by norm_num [primalDualIndicator_apply, x, s])
  obtain ⟨hBeq, hrec⟩ := finite_termination_primal hopt hfeas (by norm_num [β]) (by norm_num [β])
    hδ hmu hBx
  obtain ⟨_, ⟨hcX, hcS, hcY⟩, _⟩ := hrec e
  exact ⟨cexA, cexB, cexC, cexXStar, cexSStar, x, s, cexYStar, y, initV0 x s, β, initV x s, B,
    e, hopt, hfeas, by norm_num [β], by norm_num [β], hδ, hmu, hBx,
    hTB (dualIndicator s) (by norm_num [dualIndicator_apply, s]), hBxs, hBeq, hcX, hcS, hcY,
    one_le_awakeIndicatorXS hopt hfeas (by norm_num [β]) (by norm_num [β]) hδ hmu hBxs⟩

private lemma proxDelta_pos_of_funcProxPsi_pos {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ} {y : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hψ : 0 < funcProxPsi x s v0 v) :
    0 < proxDelta x s v0 v := by
  by_contra hle; push Not at hle
  have hreq : ∀ i : Option n, residualVec x s v0 v i = targetRho v0 v := fun i ↦ le_antisymm
    (by simpa using residualVec_le_of_proxDelta_le hfeas.residualVec_pos le_rfl (by norm_num) hle i)
    (by simpa using residualVec_ge_of_proxDelta_le hfeas.residualVec_pos le_rfl (by norm_num) hle i)
  linarith [(funcProxPsi_eq_zero_iff hfeas.residualVec_pos).mpr hreq]

private lemma exists_strict_correctorStep {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ} {y : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hA : A.HasFullRowRank) (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hψ_pos : 0 < funcProxPsi x s v0 v) :
    ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ), 0 < α ∧
      IsUTD A x s (correctorRhs x s v0 v) dx ds dy ∧
      IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy) v0 v ∧
      0 < funcProxPsi (x + α • dx) (s + α • ds) v0 v ∧
      funcProxPsi (x + α • dx) (s + α • ds) v0 v < funcProxPsi x s v0 v := by
  have hδ_pos := proxDelta_pos_of_funcProxPsi_pos hfeas hψ_pos
  obtain ⟨⟨dx, ds, dy⟩, hutd, _⟩ := existsUnique_isUTD hA
    (fun j ↦ ⟨hfeas.isStrictPrimalDualFeasible.x_pos j,
      hfeas.isStrictPrimalDualFeasible.s_pos j⟩) (correctorRhs x s v0 v)
  let f : ℝ → ℝ := fun α ↦ barrierF (x + α • dx) (s + α • ds) v0 v
  have hf_sc := isSelfConcordant1DOn_barrierF_along_corrector hutd
  have h0D : (0 : ℝ) ∈ correctorDomain x s dx ds v0 v := zero_mem_correctorDomain hfeas dx ds
  have hf''0 := deriv_deriv_barrierF_along_corrector_zero_pos hfeas hutd hδ_pos
  have hf'0 : deriv f (0 : ℝ) < 0 := by
    have hc1_pos : 0 < chiOne x s v0 v := lt_of_le_of_ne (chiOne_nonneg x s v0 v) fun h0 ↦ by
      rw [proxDelta_def, ← h0] at hδ_pos; norm_num at hδ_pos
    rw [deriv_barrierF_along_corrector_zero hfeas hutd]
    exact neg_lt_zero.mpr (sq_pos_of_pos hc1_pos)
  have hdn := hf_sc.Icc_subset_and_dampedNewton_decrease_of_boundary_atTop h0D hf''0 hf'0
    (fun t₀ ht₀ hIco ht₀_not ↦ tendsto_barrierF_atTop_corrector_boundary ht₀.1 hIco ht₀_not)
  set α₀ := (-deriv f 0) / ((1 + (-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) * deriv (deriv f) 0)
  have hα₀_pos : 0 < α₀ := by have : 0 < -deriv f 0 := neg_pos.mpr hf'0; positivity
  have hfeas_mem : ∀ α ∈ Set.Icc 0 α₀,
      IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy) v0 v := fun α hα ↦ by
    have hmem := hdn.1 hα
    refine ⟨isStrictPrimalDualFeasible_along_utd hfeas.isStrictPrimalDualFeasible hutd
      (fun j ↦ (hmem.1 j).1) (fun j ↦ (hmem.1 j).2), hfeas.isParabolicTarget, fun j ↦ ?_, ?_⟩
    · have h := hmem.2 (some j); rw [residualVec_some] at h; linarith
    · have h := hmem.2 none; rw [residualVec_none] at h; linarith
  let ψ : ℝ → ℝ := fun t ↦ funcProxPsi (x + t • dx) (s + t • ds) v0 v
  have hψ_0 : ψ 0 = funcProxPsi x s v0 v := by simp [ψ]
  have hω_pos : 0 < Conic.nesterovOmega ((-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) :=
    Conic.nesterovOmega_pos (by have : 0 < -deriv f 0 := neg_pos.mpr hf'0; positivity)
  have hψ_dec : ψ α₀ < funcProxPsi x s v0 v := by
    have h1 := hdn.2; have h0 : f 0 = barrierF x s v0 v := by simp [f]
    change Conic.nesterovOmega _ ≤ f 0 - barrierF (x + α₀ • dx) (s + α₀ • ds) v0 v at h1
    change barrierF (x + α₀ • dx) (s + α₀ • ds) v0 v - barrierOptPhi v0 v <
      barrierF x s v0 v - barrierOptPhi v0 v; linarith
  by_cases hpos : 0 < ψ α₀
  · exact ⟨α₀, dx, ds, dy, hα₀_pos, hutd, hfeas_mem α₀ ⟨hα₀_pos.le, le_rfl⟩, hpos, hψ_dec⟩
  · push Not at hpos
    have hψ_α₀ : ψ α₀ = 0 := le_antisymm hpos
      (funcProxPsi_nonneg (hfeas_mem α₀ ⟨hα₀_pos.le, le_rfl⟩).residualVec_pos)
    have hcont_ψ : ContinuousOn (fun t ↦ -ψ t) (Set.Icc 0 α₀) :=
      ((((Conic.isSelfConcordant1DOn_def _ _).mp hf_sc).2.1.continuousOn.mono hdn.1).sub
        continuousOn_const).neg
    obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hα₀_pos.le hcont_ψ
      (show -(funcProxPsi x s v0 v / 2) ∈ Set.Icc ((-ψ) 0) ((-ψ) α₀) by
        change -(funcProxPsi x s v0 v / 2) ∈ Set.Icc (-ψ 0) (-ψ α₀); rw [hψ_0, hψ_α₀]
        constructor <;> linarith)
    have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 fun h0 ↦ by
      change -ψ α = -(funcProxPsi x s v0 v / 2) at hα_eq; rw [← h0, hψ_0] at hα_eq; linarith
    change -ψ α = -(funcProxPsi x s v0 v / 2) at hα_eq
    exact ⟨α, dx, ds, dy, hα_pos, hutd, hfeas_mem α hα_mem, by linarith, by linarith⟩

private lemma cex_init_vals :
    initSigma cexX0 cexS0 = 1 / 10 ∧ initV0 cexX0 cexS0 = 2 ∧
      initV cexX0 cexS0 0 = 0 ∧ initV cexX0 cexS0 1 ^ 2 = 17 / 10 ∧
      initV cexX0 cexS0 ⬝ᵥ initV cexX0 cexS0 = 17 / 10 ∧
      targetRho (initV0 cexX0 cexS0) (initV cexX0 cexS0) = 1 / 10 ∧
      Conic.nesterovOmegaStar (1 / 100) < 1 / 1000 := by
  have hσ0 : initSigma cexX0 cexS0 = 1 / 10 := by
    rw [initSigma_def]; exact le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by norm_num [cexX0, cexS0]))
      ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ by fin_cases j <;> norm_num [cexX0, cexS0])
  have hsx0 : cexS0 ⬝ᵥ cexX0 = 19 / 10 := by
    simp [cexX0, cexS0, dotProduct, Fin.sum_univ_two]; norm_num
  have hv0 : initV0 cexX0 cexS0 = 2 := by rw [initV0_def, hsx0, hσ0]; norm_num
  have hv_0 : initV cexX0 cexS0 0 = 0 := by rw [initV_apply, hσ0]; norm_num [cexX0, cexS0]
  have hv_1 : initV cexX0 cexS0 1 ^ 2 = 17 / 10 := by
    rw [initV_apply, hσ0, Real.sq_sqrt (by norm_num [cexX0, cexS0])]; norm_num [cexX0, cexS0]
  have hvv : initV cexX0 cexS0 ⬝ᵥ initV cexX0 cexS0 = 17 / 10 := by
    rw [dotProduct, Fin.sum_univ_two, ← sq, ← sq, hv_0, hv_1]; norm_num
  have hω_lt : Conic.nesterovOmegaStar (1 / 100) < 1 / 1000 := by
    rw [Conic.nesterovOmegaStar_def, show -(1 / 100 : ℝ) - Real.log (1 - 1 / 100) =
      -(1 / 100) + Real.log (1 - (1 / 100 : ℝ))⁻¹ by rw [Real.log_inv]; ring]
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 - 1 / 100)⁻¹ by norm_num)
    norm_num at hlog ⊢; linarith
  exact ⟨hσ0, hv0, hv_0, hv_1, hvv, by rw [targetRho_init, hσ0], hω_lt⟩

private lemma cex_step0_exists :
    let dx0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 107 / 165 else -(107 / 165)
    let ds0 : Fin 2 → ℝ := fun _ ↦ -(20 / 11); let dy0 : Fin 1 → ℝ := fun _ ↦ 20 / 11
    ∃ α₀ ∈ Set.Ioo (0 : ℝ) (1 / 10),
      IsStrictPrimalDualFeasible cexA cexB cexC cexX0 cexS0 cexY0 ∧
      IsUTD cexA cexX0 cexS0 (tptfmPredRhs (initV0 cexX0 cexS0) (initV cexX0 cexS0))
        dx0 ds0 dy0 ∧
      IsFeasibleTargetPair cexA cexB cexC (cexX0 + α₀ • dx0) (cexS0 + α₀ • ds0)
        (cexY0 + α₀ • dy0) ((1 - α₀) * initV0 cexX0 cexS0) ((1 - α₀) • initV cexX0 cexS0) ∧
      funcProxPsi (cexX0 + α₀ • dx0) (cexS0 + α₀ • ds0)
        ((1 - α₀) * initV0 cexX0 cexS0) ((1 - α₀) • initV cexX0 cexS0) =
        Conic.nesterovOmegaStar (1 / 100) := by
  intro dx0 ds0 dy0
  obtain ⟨hσ0, hv0_0_eq, hv_0_0, hv_0_1sq, hvv0, hρ0, hω_lt⟩ := cex_init_vals
  have hs0Feas : IsStrictPrimalDualFeasible cexA cexB cexC cexX0 cexS0 cexY0 :=
    isStrictPrimalDualFeasible_iff.mpr
      ⟨⟨by ext i; fin_cases i; simp [cexA, cexB, cexX0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
           norm_num, Fin.forall_fin_two.mpr ⟨by norm_num [cexX0], by norm_num [cexX0]⟩⟩,
        by ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
          norm_num [cexA, cexC, cexS0, cexY0, Matrix.mulVec, dotProduct],
        Fin.forall_fin_two.mpr ⟨by norm_num [cexS0], by norm_num [cexS0]⟩⟩
  have hutd0 : IsUTD cexA cexX0 cexS0 (tptfmPredRhs (initV0 cexX0 cexS0) (initV cexX0 cexS0))
      dx0 ds0 dy0 := by
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [tptfmPredRhs_apply, hvv0, hρ0, Fintype.card_fin, hv_0_0]
      norm_num [cexX0, cexS0, dx0, ds0]
    · rw [tptfmPredRhs_apply, hvv0, hρ0, Fintype.card_fin, hv_0_1sq]
      norm_num [cexX0, cexS0, dx0, ds0]
    · ext i; fin_cases i; simp [cexA, dx0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        norm_num [cexA, ds0, dy0, Matrix.mulVec, dotProduct]
  let xC := fun t : ℝ ↦ cexX0 + t • dx0; let sC := fun t : ℝ ↦ cexS0 + t • ds0
  let yC := fun t : ℝ ↦ cexY0 + t • dy0; let v0C := fun t : ℝ ↦ (1 - t) * initV0 cexX0 cexS0
  let vC := fun t : ℝ ↦ (1 - t) • initV cexX0 cexS0
  have hfeas_t : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
      IsFeasibleTargetPair cexA cexB cexC (xC t) (sC t) (yC t) (v0C t) (vC t) := fun t ht ↦ by
    have hxs_t : ∀ j, 0 < xC t j ∧ 0 < sC t j := Fin.forall_fin_two.mpr
      ⟨⟨by simp [xC, cexX0, dx0]; linarith [ht.1], by simp [sC, cexS0, ds0]; linarith [ht.2]⟩,
       ⟨by simp [xC, cexX0, dx0]; linarith [ht.2], by simp [sC, cexS0, ds0]; linarith [ht.2]⟩⟩
    refine ⟨isStrictPrimalDualFeasible_along_utd hs0Feas hutd0 (fun j ↦ (hxs_t j).1)
        (fun j ↦ (hxs_t j).2), ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [isParabolicTarget_iff]
      have hdot : vC t ⬝ᵥ vC t = (1 - t) ^ 2 * (17 / 10) := by
        have h : vC t ⬝ᵥ vC t = ((1 - t) * initV cexX0 cexS0 0) ^ 2 +
            ((1 - t) * initV cexX0 cexS0 1) ^ 2 := by simp [vC, dotProduct, Fin.sum_univ_two, sq]
        rw [h, hv_0_0, mul_zero, zero_pow two_ne_zero, zero_add, mul_pow, hv_0_1sq]
      rw [hdot]; dsimp only [v0C]; rw [hv0_0_eq]; nlinarith [ht.1, ht.2]
    · simp only [vC, Pi.smul_apply, smul_eq_mul, hv_0_0, mul_zero, sq]
      exact mul_pos (hxs_t 0).1 (hxs_t 0).2
    · change ((1 - t) * initV cexX0 cexS0 1) ^ 2 < (cexX0 1 + t * dx0 1) * (cexS0 1 + t * ds0 1)
      rw [mul_pow, hv_0_1sq]; norm_num [cexX0, cexS0, dx0, ds0]; nlinarith [ht.1, ht.2]
    · simp only [sC, xC, v0C, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, hv0_0_eq]; norm_num [cexX0, cexS0, dx0, ds0]; nlinarith [ht.1, ht.2]
  have hfeas_tenth := hfeas_t (1 / 10) (by norm_num)
  have hρ_tenth : targetRho (v0C (1 / 10)) (vC (1 / 10)) = 141 / 1000 := by
    rw [targetRho_greedy_eq, hρ0, hvv0, Fintype.card_fin]; norm_num
  have hr_none : residualVec (xC (1 / 10)) (sC (1 / 10)) (v0C (1 / 10)) (vC (1 / 10)) none =
      11 / 75 := by
    rw [residualVec_none]; dsimp [xC, sC, v0C]; rw [hv0_0_eq]
    simp [dotProduct, Fin.sum_univ_two, cexX0, cexS0, dx0, ds0]; norm_num
  have hr_0 : residualVec (xC (1 / 10)) (sC (1 / 10)) (v0C (1 / 10)) (vC (1 / 10)) (some 0) =
      408 / 3025 := by
    rw [residualVec_some]; dsimp [xC, sC, vC]; rw [hσ0]; norm_num [cexX0, cexS0, dx0, ds0]
  have hr_1 : residualVec (xC (1 / 10)) (sC (1 / 10)) (v0C (1 / 10)) (vC (1 / 10)) (some 1) =
      51349 / 363000 := by
    rw [residualVec_some]; dsimp [xC, sC, vC]
    rw [mul_pow, hσ0, Real.sq_sqrt (by norm_num [cexX0, cexS0])]
    norm_num [cexX0, cexS0, dx0, ds0]
  have hψ_tenth : 1 / 1000 <
      funcProxPsi (xC (1 / 10)) (sC (1 / 10)) (v0C (1 / 10)) (vC (1 / 10)) := by
    rw [funcProxPsi_eq_neg_sum_log hfeas_tenth.residualVec_pos, Fintype.sum_option,
      Fin.sum_univ_two, hr_none, hr_0, hr_1, hρ_tenth, ← add_assoc,
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by positivity) (by norm_num)]
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((11 / 75) / (141 / 1000)) *
      ((408 / 3025) / (141 / 1000)) * ((51349 / 363000) / (141 / 1000)) by norm_num)
    norm_num at hlog; linarith
  have hω_pos : 0 < Conic.nesterovOmegaStar (1 / 100) :=
    Conic.nesterovOmegaStar_pos (by norm_num) (by norm_num)
  let rC : Option (Fin 2) → ℝ → ℝ := fun i t ↦ residualVec (xC t) (sC t) (v0C t) (vC t) i
  have hrC_cont : ∀ i, Continuous (rC i) := fun i ↦ by cases i with
    | none => simp only [rC, residualVec_none, dotProduct]; fun_prop
    | some j => simp only [rC, residualVec_some, vC, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hρC_cont : Continuous (fun t ↦ targetRho (v0C t) (vC t)) := by
    simp only [targetRho_def, dotProduct, vC, Pi.smul_apply, smul_eq_mul]; fun_prop
  let ψC : ℝ → ℝ := fun t ↦ funcProxPsi (xC t) (sC t) (v0C t) (vC t)
  have hψC_cont : ContinuousOn ψC (Set.Icc 0 (1 / 10)) := by
    have hr_log : ∀ i : Option (Fin 2), ContinuousOn (fun t ↦ Real.log (rC i t))
        (Set.Icc 0 (1 / 10)) := fun i ↦
      (hrC_cont i).continuousOn.log fun t ht ↦ ((hfeas_t t ht).residualVec_pos i).ne'
    have hphi_c : ContinuousOn (fun t ↦ -((Fintype.card (Fin 2) : ℝ) + 1) *
        Real.log (targetRho (v0C t) (vC t))) (Set.Icc 0 (1 / 10)) :=
      continuousOn_const.mul (hρC_cont.continuousOn.log fun t ht ↦
        (targetRho_pos (hfeas_t t ht).isParabolicTarget).ne')
    refine ((((hr_log none).add ((hr_log (some 0)).add (hr_log (some 1)))).neg).sub
      hphi_c).congr fun t _ ↦ ?_
    simp only [ψC, funcProxPsi_def, barrierF_def, barrierOptPhi_def, Fin.sum_univ_two, rC,
      residualVec_none, residualVec_some, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
  have hψC_0 : ψC 0 = 0 := by
    simpa [ψC, xC, sC, v0C, vC] using funcProxPsi_init hs0Feas.x_pos hs0Feas.s_pos
  obtain ⟨α₀, hα₀_Icc, hα₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 10) hψC_cont
    (show Conic.nesterovOmegaStar (1 / 100) ∈ Set.Icc (ψC 0) (ψC (1 / 10)) by
      rw [hψC_0]; exact ⟨hω_pos.le, by linarith⟩)
  have hα₀_pos : 0 < α₀ := lt_of_le_of_ne hα₀_Icc.1 fun h0 ↦ by linarith [h0 ▸ hα₀_eq]
  have hα₀_lt : α₀ < 1 / 10 := lt_of_le_of_ne hα₀_Icc.2 fun h10 ↦ by
    change ψC α₀ = Conic.nesterovOmegaStar (1 / 100) at hα₀_eq; rw [h10] at hα₀_eq; linarith
  exact ⟨α₀, ⟨hα₀_pos, hα₀_lt⟩, hs0Feas, hutd0, hfeas_t α₀ hα₀_Icc, hα₀_eq⟩

private lemma cex_x0_le_x1_of_step {α₀ : ℝ} {x s : Fin 2 → ℝ} {y : Fin 1 → ℝ}
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) (1 / 10))
    (hfeas : IsFeasibleTargetPair cexA cexB cexC x s y
      ((1 - α₀) * initV0 cexX0 cexS0) ((1 - α₀) • initV cexX0 cexS0))
    (hψ : funcProxPsi x s ((1 - α₀) * initV0 cexX0 cexS0) ((1 - α₀) • initV cexX0 cexS0) ≤
      Conic.nesterovOmegaStar (1 / 100)) : x 0 ≤ x 1 := by
  obtain ⟨_, _, hv_0_0, hv_0_1sq, hvv0, hρ0, _⟩ := cex_init_vals
  have hcPlus_ub : cPlus (1 / 100) ≤ 1001 / 500 := by
    rw [cPlus_def]; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hρ1_ub :
      targetRho ((1 - α₀) * initV0 cexX0 cexS0) ((1 - α₀) • initV cexX0 cexS0) ≤ 47 / 300 := by
    rw [targetRho_greedy_eq, hρ0, hvv0, Fintype.card_fin]; nlinarith [hα₀.1, hα₀.2]
  have hρ1_pos := targetRho_pos hfeas.isParabolicTarget
  have hr0_ub := (residualVec_div_targetRho_bounds hfeas.residualVec_pos hψ (some 0)).2
  have hx0s0 : x 0 * s 0 < 1 / 3 := by
    have h1 : x 0 * s 0 = residualVec x s ((1 - α₀) * initV0 cexX0 cexS0)
        ((1 - α₀) • initV cexX0 cexS0) (some 0) := by
      rw [residualVec_some]
      change x 0 * s 0 = x 0 * s 0 - ((1 - α₀) * initV cexX0 cexS0 0) ^ 2; rw [hv_0_0]; ring
    linarith [mul_le_mul hcPlus_ub hρ1_ub hρ1_pos.le (by norm_num)]
  have hx1s1 : 5 / 6 < x 1 * s 1 := by
    have h2 : (5 / 6 : ℝ) < ((1 - α₀) * initV cexX0 cexS0 1) ^ 2 := by
      rw [mul_pow, hv_0_1sq]; nlinarith [hα₀.1, hα₀.2]
    exact h2.trans (by simpa using hfeas.sq_lt_mul 1)
  have hxsum : x 0 + x 1 = 1 := by
    simpa [cexA, cexB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun hfeas.isStrictPrimalDualFeasible.primal_eq 0
  have hsrel : s 1 = s 0 + 1 := by
    have hd0 := congrFun hfeas.isStrictPrimalDualFeasible.dual_eq 0
    have hd1 := congrFun hfeas.isStrictPrimalDualFeasible.dual_eq 1
    simp only [cexA, cexC, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one, Pi.add_apply] at hd0 hd1; norm_num at hd0 hd1; linarith
  have hx1p := hfeas.isStrictPrimalDualFeasible.x_pos 1
  have hs0p := hfeas.isStrictPrimalDualFeasible.s_pos 0
  by_contra hgt; push Not at hgt
  have hs0_lt : s 0 < 2 / 3 := by nlinarith
  have hs1_lt : s 1 < 5 / 3 := by linarith
  nlinarith

/-- Counterexample refuting `\label{cor-Complex}` (`main.tex:1527–1538`) for `TPTFM` when no uniform
positive lower bound `0 < βMin ≤ βSeq k` is imposed on `βSeq k ∈ [0, r / (2 + r))`: on
`Fin 1 × Fin 2` with `r = 1 / 100` and `βSeq k = 0 < r / (2 + r)`, a valid `IsTPTFMSeq` exists that
never reaches `IsFinTermZone` (for any `β ≥ 0`) and never recovers `optBasis xStar` at any step
`k : ℕ`. -/
theorem cor_complex_tptfm_zero_tol_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c xStar sStar : Fin 2 → ℝ)
      (yStar : Fin 1 → ℝ) (r : ℝ) (xSeq sSeq : ℕ → Fin 2 → ℝ) (ySeq : ℕ → Fin 1 → ℝ)
      (v0Seq : ℕ → ℝ) (vSeq : ℕ → Fin 2 → ℝ) (βSeq : ℕ → ℝ),
      IsUniqueStrictCompOpt A b c xStar sStar yStar ∧
      Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧ 0 < r ∧ r < 1 ∧
      (∀ k, 0 ≤ βSeq k ∧ βSeq k < r / (2 + r)) ∧
      IsTPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq βSeq ∧
      ∀ k : ℕ, (∀ β : ℝ, 0 ≤ β → ¬ IsFinTermZone (xSeq k) (sSeq k) xStar sStar
          (v0Seq k) (vSeq k) β) ∧
        ¬ RecoversOptBasis A b c xStar sStar (xSeq k) (sSeq k) yStar := by
  let dx0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 107 / 165 else -(107 / 165)
  let ds0 : Fin 2 → ℝ := fun _ ↦ -(20 / 11); let dy0 : Fin 1 → ℝ := fun _ ↦ 20 / 11
  obtain ⟨hopt, hB_opt, hpi, hA⟩ := fin12_counterex_opt
  obtain ⟨_, hv0_0_eq, _, _, _, _, _⟩ := cex_init_vals
  obtain ⟨α₀, hα₀, hs0Feas, hutd0, hfeas1, hψ1⟩ := cex_step0_exists
  let r : ℝ := 1 / 100; have ⟨hr0, hr1⟩ : 0 < r ∧ r < 1 := by norm_num [r]
  have hω_pos : 0 < Conic.nesterovOmegaStar r := Conic.nesterovOmegaStar_pos hr0 hr1
  have hfeas0 := isFeasibleTargetPair_init hs0Feas
  let x1 := cexX0 + α₀ • dx0; let s1 := cexS0 + α₀ • ds0; let y1 := cexY0 + α₀ • dy0
  let v0_1 := (1 - α₀) * initV0 cexX0 cexS0; let v_1 := (1 - α₀) • initV cexX0 cexS0
  let State := {st : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) //
    IsFeasibleTargetPair cexA cexB cexC st.1 st.2.1 st.2.2 v0_1 v_1 ∧
      0 < funcProxPsi st.1 st.2.1 v0_1 v_1 ∧
      funcProxPsi st.1 st.2.1 v0_1 v_1 ≤ Conic.nesterovOmegaStar r}
  let corrStep : State → State := fun st ↦
    let ex := exists_strict_correctorStep hA st.2.1 st.2.2.1
    let α := ex.choose; let ex1 := ex.choose_spec; let dx := ex1.choose
    let ex2 := ex1.choose_spec; let ds := ex2.choose; let ex3 := ex2.choose_spec
    ⟨(st.1.1 + α • dx, st.1.2.1 + α • ds, st.1.2.2 + α • ex3.choose),
      ⟨ex3.choose_spec.2.2.1, ex3.choose_spec.2.2.2.1, ex3.choose_spec.2.2.2.2.le.trans st.2.2.2⟩⟩
  let corrSeq : ℕ → State := Nat.rec ⟨(x1, s1, y1), hfeas1, hψ1 ▸ hω_pos, hψ1.le⟩
    fun _ st ↦ corrStep st
  let xSeq : ℕ → Fin 2 → ℝ := fun k ↦ match k with | 0 => cexX0 | k + 1 => (corrSeq k).1.1
  let sSeq : ℕ → Fin 2 → ℝ := fun k ↦ match k with | 0 => cexS0 | k + 1 => (corrSeq k).1.2.1
  let ySeq : ℕ → Fin 1 → ℝ := fun k ↦ match k with | 0 => cexY0 | k + 1 => (corrSeq k).1.2.2
  let v0Seq : ℕ → ℝ := fun k ↦ match k with | 0 => initV0 cexX0 cexS0 | _ + 1 => v0_1
  let vSeq : ℕ → Fin 2 → ℝ := fun k ↦ match k with | 0 => initV cexX0 cexS0 | _ + 1 => v_1
  let βSeq : ℕ → ℝ := fun _ ↦ 0
  have hTPTFM : IsTPTFMSeq cexA cexB cexC r xSeq sSeq ySeq v0Seq vSeq βSeq := by
    refine ⟨hs0Feas, rfl, rfl, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨hfeas0, le_rfl, by norm_num [r], Or.inl ⟨(proxDelta_init cexX0 cexS0).le, α₀,
        dx0, ds0, dy0, ⟨hα₀.1, hα₀.2.trans (by norm_num)⟩, hutd0, rfl, rfl, rfl, rfl, rfl,
        hfeas1, Or.inl hψ1⟩⟩
    | succ k =>
      let st := corrSeq k; let ex := exists_strict_correctorStep hA st.2.1 st.2.2.1
      have hs := ex.choose_spec.choose_spec.choose_spec.choose_spec
      refine ⟨st.2.1, le_rfl, by norm_num [r], Or.inr
        ⟨proxDelta_pos_of_funcProxPsi_pos st.2.1 st.2.2.1, rfl, rfl, _, _, _, _, hs.1, hs.2.1,
          rfl, rfl, rfl, hs.2.2.1, hs.2.2.2.2, fun hpos ↦ False.elim (lt_irrefl 0 hpos)⟩⟩
  refine ⟨cexA, cexB, cexC, cexXStar, cexSStar, cexYStar, r, xSeq, sSeq, ySeq, v0Seq, vSeq, βSeq,
    hopt, by simp, hr0, hr1, fun _ ↦ ⟨le_rfl, by norm_num [r]⟩, hTPTFM, fun k ↦ ?_⟩
  have hv0_le_mu : ∀ {v0 : ℝ} {v : Fin 2 → ℝ},
      IsParabolicTarget v0 v → v0 ≤ targetMuStar v0 v := fun {v0 v} ht ↦ by
    have hv0 : 0 < v0 := pos_of_isParabolicTarget ht
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [targetMuStar_def, le_div_iff₀ (sub_pos.mpr ht)]; nlinarith
  have hv0_1_gt : 9 / 5 < v0_1 := by dsimp [v0_1]; rw [hv0_0_eq]; nlinarith [hα₀.2]
  have hnot_zone : ∀ β : ℝ, 0 ≤ β → ¬ IsFinTermZone (xSeq k) (sSeq k) cexXStar cexSStar
      (v0Seq k) (vSeq k) β := fun β hβ hzone ↦ by
    have hmu_lt := hzone.2; rw [hpi, Fintype.card_fin] at hmu_lt
    cases k with
    | zero =>
      have h1 := hv0_le_mu hfeas0.isParabolicTarget
      have h2 : targetMuStar (initV0 cexX0 cexS0) (initV cexX0 cexS0) <
          (1 - β) * 1 / (↑2 + 1) := hmu_lt
      rw [hv0_0_eq] at h1 h2; norm_num at h2; linarith
    | succ k =>
      have h1 := hv0_le_mu hfeas1.isParabolicTarget
      change targetMuStar v0_1 v_1 < (1 - β) * 1 / (↑2 + 1) at hmu_lt
      norm_num at hmu_lt; linarith
  have hx0_le_x1 : xSeq k 0 ≤ xSeq k 1 := by
    cases k with
    | zero => norm_num [xSeq, cexX0]
    | succ k => exact cex_x0_le_x1_of_step hα₀ (corrSeq k).2.1 (corrSeq k).2.2.2
  refine ⟨hnot_zone, fun hrec ↦ ?_⟩
  let B : Finset (Fin 2) := {1}
  let e : Fin 1 ≃ {i : Fin 2 // i ∈ B} := ⟨fun _ ↦ ⟨1, Finset.mem_singleton_self 1⟩, fun _ ↦ 0,
    fun i ↦ by fin_cases i; rfl, fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.2).symm⟩
  have hTB : IsTrialBasis (Fintype.card (Fin 1)) (primalIndicator (xSeq k)) B :=
    isTrialBasis_iff.mpr ⟨by simp [B], fun i hi j hj ↦ by
      rcases Finset.mem_singleton.mp hi with rfl; fin_cases j
      exacts [hx0_le_x1, (hj (Finset.mem_singleton_self 1)).elim]⟩
  have hBeq := (hrec (primalIndicator (xSeq k)) (by simp) B hTB e).1
  rw [hB_opt] at hBeq; exact absurd hBeq (by decide)
end Witness
end Papers.arxiv_2412_14934
