module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09295.SafeguardAlgebra
public import Papers.arxiv_2402_09295.SingularExpansion

/-!
# Pointwise and Two-Step Safeguarded Cone Estimates

One-dimensional null-space orientation lemmas, pointwise Newton step estimates on the singular
cone $\hat{W}$, uniform bounds on safeguarded extrapolation weights $\lambda^a \gamma$, and
two-step cone-invariance, quadratic range, and null-space contraction estimates for
$\gamma\mathrm{NAA}(\hat{r})$ (`arXiv:2402.09295`, Section 3, Theorem 3.1).

## Main declarations

- `exists_unit_nullGen`: unit generator $\varphi_0 \in N$ representing $P_N v$ when $\dim N = 1$.
- `HasConeStepExpansion`, `pointwise_cone_step_estimates`: pointwise Newton step and
  null-space sign-preservation estimates on $\hat{W}$.
- `safeguarded_weight_bounds`: uniform bounds on $\lambda^a$ and $\mu = \lambda^a \gamma$ for
  Algorithm 6 (`\label{alg:adapgsg}`).
- `safeguarded_two_step_bounds`: single safeguarded step bounds for quadratic range decay
  (`\label{range-bd-main-chap3}`), null-space orientation preservation, null-space contraction
  (`\label{null-rate-of-convergence-main-chap3}`), and cone aspect ratio control.

## Source correspondence

- Section 3 (`DaPoRe24_ACSE.tex:720-738`), Theorem 3.1 (`\label{thm:convergence-chap3}`):
  `pointwise_cone_step_estimates`, `safeguarded_weight_bounds`, and `safeguarded_two_step_bounds`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2402_09295

section OneDimNullOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `dim (nullSubspace A) = 1` and `φ ∈ nullSubspace A` is nonzero, `φ₀ = ‖φ‖⁻¹ • φ` is a
unit generator of `nullSubspace A` representing every `nullProj A v` as
`⟪nullProj A v, φ₀⟫ • φ₀` with `‖nullProj A v‖ = |⟪nullProj A v, φ₀⟫|`. -/
lemma exists_unit_nullGen {A : E →L[ℝ] E} {φ : E}
    (hdim : Module.finrank ℝ (nullSubspace A) = 1)
    (hφ_mem : φ ∈ nullSubspace A) (hφ_ne : φ ≠ 0) :
    ∃ φ₀ : E, φ₀ ∈ nullSubspace A ∧ ‖φ₀‖ = 1 ∧
      ∀ v : E, nullProj A v = (inner ℝ (nullProj A v) φ₀) • φ₀ ∧
        ‖nullProj A v‖ = |inner ℝ (nullProj A v) φ₀| := by
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  let φ₀ : E := ‖φ‖⁻¹ • φ
  have hφ₀_mem : φ₀ ∈ nullSubspace A := (nullSubspace A).smul_mem _ hφ_mem
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    dsimp [φ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hφ_pos, inv_mul_cancel₀ hφ_pos.ne']
  have hφ₀_ne : φ₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  let φSub : nullSubspace A := ⟨φ₀, hφ₀_mem⟩
  have hφSub_ne : φSub ≠ 0 := fun h ↦ hφ₀_ne (congrArg Subtype.val h)
  refine ⟨φ₀, hφ₀_mem, hφ₀_norm, fun v ↦ ?_⟩
  obtain ⟨s, hs⟩ :=
    (finrank_eq_one_iff_of_ne_zero' φSub hφSub_ne).mp hdim ⟨nullProj A v, nullProj_mem A v⟩
  have hs_val : s • φ₀ = nullProj A v := congrArg Subtype.val hs
  have hs_eq : inner ℝ (nullProj A v) φ₀ = s := by
    rw [← hs_val, real_inner_smul_left, real_inner_self_eq_norm_sq, hφ₀_norm]
    ring
  refine ⟨by rw [hs_eq, hs_val], ?_⟩
  rw [← hs_val, norm_smul, Real.norm_eq_abs, hφ₀_norm, mul_one, hs_val, hs_eq]

/-- Perturbation of a nonzero real scalar `c` by at most `b < |c|` preserves strict sign
(`0 < a * c`) and yields `|c| - b ≤ |a| ≤ |c| + b`. -/
private lemma sign_preservation_of_abs_sub_le {a c b : ℝ}
    (hab : |a - c| ≤ b) (hc0 : 0 < |c|) (hbc : b < |c|) :
    0 < a * c ∧ |c| - b ≤ |a| ∧ |a| ≤ |c| + b := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg] at hc0 hbc ⊢
    have ha_neg : a < 0 := by linarith
    rw [abs_of_neg ha_neg]
    exact ⟨mul_pos_of_neg_of_neg ha_neg hneg, by linarith, by linarith⟩
  · simp at hc0
  · rw [abs_of_pos hpos] at hc0 hbc ⊢
    have ha_pos : 0 < a := by linarith
    rw [abs_of_pos ha_pos]
    exact ⟨mul_pos ha_pos hpos, by linarith, by linarith⟩

/-- A nontrivial nonnegative combination of two nonzero reals of the same strict sign has the
same strict sign and absolute value equal to the sum of absolute values. -/
private lemma same_sign_sum_bounds {a b u v : ℝ}
    (hab : 0 < a * b) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < (u * a + v * b) * a ∧ |u * a + v * b| = u * |a| + v * |b| := by
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hsum_pos : 0 < u * a + v * b := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · linarith [mul_pos (show 0 < v by linarith) hb]
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' ha) (mul_nonneg hv hb.le)
    rw [abs_of_pos hsum_pos, abs_of_pos ha, abs_of_pos hb]
    exact ⟨mul_pos hsum_pos ha, rfl⟩
  · have hsum_neg : u * a + v * b < 0 := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · linarith [mul_neg_of_pos_of_neg (show 0 < v by linarith) hb]
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hu' ha)
          (mul_nonpos_of_nonneg_of_nonpos hv hb.le)
    rw [abs_of_neg hsum_neg, abs_of_neg ha, abs_of_neg hb]
    exact ⟨mul_pos_of_neg_of_neg hsum_neg ha, by ring⟩

/-- Subtracting a strictly dominated term `v * b` (with `v * |b| ≤ q * (u * |a|)`, `q < 1`) from
`u * a` (where `a, b` have the same strict sign and `u > 0`) preserves strict sign and leaves
magnitude at least `(1 - q) * (u * |a|)`. -/
private lemma opp_sign_dom_bounds {a b u v q : ℝ}
    (hab : 0 < a * b) (hu : 0 < u) (_hv : 0 ≤ v) (_hq0 : 0 ≤ q) (hq1 : q < 1)
    (hdom : v * |b| ≤ q * (u * |a|)) :
    0 < (u * a - v * b) * a ∧ (1 - q) * (u * |a|) ≤ |u * a - v * b| := by
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [abs_of_pos ha, abs_of_pos hb] at hdom ⊢
    have hua : 0 < u * a := mul_pos hu ha
    have hsub_pos : 0 < u * a - v * b := sub_pos.mpr (lt_of_le_of_lt hdom (by nlinarith))
    rw [abs_of_pos hsub_pos]
    exact ⟨mul_pos hsub_pos ha, by nlinarith⟩
  · simp only [abs_of_neg ha, abs_of_neg hb] at hdom ⊢
    have hua : 0 < u * (-a) := mul_pos hu (neg_pos.mpr ha)
    have hlt : v * (-b) < u * (-a) :=
      lt_of_le_of_lt hdom (by simpa only [one_mul] using mul_lt_mul_of_pos_right hq1 hua)
    have hsub_neg : u * a - v * b < 0 := by linarith
    rw [abs_of_neg hsub_neg]
    exact ⟨mul_pos_of_neg_of_neg hsub_neg ha, by nlinarith⟩

end OneDimNullOrientation

section PointwiseConeStepEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise asymptotic expansion bundle produced by `singular_newton_step_expansion` at `y`. -/
def HasConeStepExpansion (f : E → E) (xStar : E)
    (C_T C_R C_w c : ℝ) (y : E) : Prop :=
  let A := fderiv ℝ f xStar
  let e := y - xStar
  IsUnit (fderiv ℝ f y) ∧
  ‖singularMixedOp f xStar y‖ ≤ C_T ∧
  ‖newtonStep f y -
    (-(1 / 2 : ℝ) • nullProj A e +
      (singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) (rangeProj A e))‖ ≤
    c * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ∧
  ‖newtonNext f y - xStar -
    ((1 / 2 : ℝ) • nullProj A e + singularMixedOp f xStar y (rangeProj A e))‖ ≤
    c * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ∧
  ‖rangeProj A (newtonNext f y - xStar)‖ ≤ C_R * ‖e‖ ^ 2 ∧
  (1 / 4 : ℝ) * ‖nullProj A e‖ ≤ ‖nullProj A (newtonNext f y - xStar)‖ ∧
  ‖nullProj A (newtonNext f y - xStar)‖ ≤ (3 / 4 : ℝ) * ‖nullProj A e‖ ∧
  ‖newtonStep f y‖ ≤ C_w * ‖e‖

/-- Unfolding lemma for `HasConeStepExpansion`. -/
lemma hasConeStepExpansion_iff (f : E → E) (xStar : E)
    (C_T C_R C_w c : ℝ) (y : E) :
    HasConeStepExpansion f xStar C_T C_R C_w c y ↔
      let A := fderiv ℝ f xStar
      let e := y - xStar
      IsUnit (fderiv ℝ f y) ∧
      ‖singularMixedOp f xStar y‖ ≤ C_T ∧
      ‖newtonStep f y -
        (-(1 / 2 : ℝ) • nullProj A e +
          (singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) (rangeProj A e))‖ ≤
        c * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ∧
      ‖newtonNext f y - xStar -
        ((1 / 2 : ℝ) • nullProj A e + singularMixedOp f xStar y (rangeProj A e))‖ ≤
        c * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ∧
      ‖rangeProj A (newtonNext f y - xStar)‖ ≤ C_R * ‖e‖ ^ 2 ∧
      (1 / 4 : ℝ) * ‖nullProj A e‖ ≤ ‖nullProj A (newtonNext f y - xStar)‖ ∧
      ‖nullProj A (newtonNext f y - xStar)‖ ≤ (3 / 4 : ℝ) * ‖nullProj A e‖ ∧
      ‖newtonStep f y‖ ≤ C_w * ‖e‖ :=
  Iff.rfl

/-- Pointwise consequences of `HasConeStepExpansion` on `singularCone` when
`(C_T + 1) * sigmaHat + c * sigmaHat ^ 2 + 2 * c * rhoHat ≤ ε₀` with `ε₀ < 1 / 2`. -/
lemma pointwise_cone_step_estimates {f : E → E} {xStar φ₀ : E}
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hφ₀_norm : ‖φ₀‖ = 1)
    (hφ₀_rep : ∀ v : E,
      nullProj (fderiv ℝ f xStar) v = (inner ℝ (nullProj (fderiv ℝ f xStar) v) φ₀) • φ₀ ∧
      ‖nullProj (fderiv ℝ f xStar) v‖ = |inner ℝ (nullProj (fderiv ℝ f xStar) v) φ₀|)
    {C_T C_R C_w c rhoHat sigmaHat ε₀ : ℝ}
    (hCT : 0 < C_T) (hCw : 0 < C_w) (hc : 0 < c)
    (hrho0 : 0 < rhoHat) (hsigma0 : 0 < sigmaHat) (hsigma1 : sigmaHat ≤ 1)
    (hε0 : 0 ≤ ε₀) (hε_half : ε₀ < 1 / 2)
    (hε_bound : (C_T + 1) * sigmaHat + c * sigmaHat ^ 2 + 2 * c * rhoHat ≤ ε₀)
    {y : E} (hy : y ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat)
    (hexp : HasConeStepExpansion f xStar C_T C_R C_w c y) :
    let A := fderiv ℝ f xStar
    let e := y - xStar
    let eN := nullProj A e
    let α := inner ℝ eN φ₀
    0 < ‖eN‖ ∧
    ‖e‖ ≤ 2 * ‖eN‖ ∧
    ((1 / 2 : ℝ) - ε₀) * ‖eN‖ ≤ ‖newtonStep f y‖ ∧
    ‖newtonStep f y‖ ≤ ((1 / 2 : ℝ) + ε₀) * ‖eN‖ ∧
    ‖newtonStep f y‖ ≤ 2 * C_w * ‖eN‖ ∧
    ‖nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN‖ ≤ ε₀ * ‖eN‖ ∧
    ‖nullProj A (newtonNext f y - xStar) + nullProj A (newtonStep f y)‖ ≤ 2 * ε₀ * ‖eN‖ ∧
    0 < inner ℝ (nullProj A (newtonNext f y - xStar)) φ₀ * α ∧
    0 < (-inner ℝ (nullProj A (newtonStep f y)) φ₀) * α ∧
    ((1 / 2 : ℝ) - ε₀) * ‖eN‖ ≤ ‖nullProj A (newtonStep f y)‖ := by
  obtain ⟨_, hT_norm, hw_exp, hnext_exp, _, _, _, hw_norm⟩ := hexp
  let A := fderiv ℝ f xStar
  let e := y - xStar
  let eN := nullProj A e
  let eR := rangeProj A e
  let α := inner ℝ eN φ₀
  obtain ⟨heN_pos, _⟩ := nullProj_sub_ne_zero_of_mem_singularCone hsigma0 hy
  have hy_cone := hy
  rw [mem_singularCone_iff, dist_eq_norm] at hy_cone
  have he_le_N : ‖e‖ ≤ 2 * ‖eN‖ :=
    (norm_sub_le_of_mem_singularCone hperp hy).trans (by gcongr; linarith)
  have heR_le : ‖eR‖ ≤ sigmaHat * ‖eN‖ := hy_cone.2.le
  have heR_div : ‖eR‖ ^ 2 / ‖eN‖ ≤ sigmaHat ^ 2 * ‖eN‖ := by
    rw [div_le_iff₀ heN_pos]
    exact (pow_le_pow_left₀ (norm_nonneg _) heR_le 2).trans (le_of_eq (by ring))
  have hrem_bound :
      c * (‖e‖ ^ 2 + ‖eR‖ ^ 2 / ‖eN‖) ≤ (2 * c * rhoHat + c * sigmaHat ^ 2) * ‖eN‖ := by
    have he2 : ‖e‖ ^ 2 ≤ (2 * rhoHat) * ‖eN‖ := by
      calc ‖e‖ ^ 2 = ‖e‖ * ‖e‖ := sq _
        _ ≤ rhoHat * (2 * ‖eN‖) := mul_le_mul hy_cone.1.le he_le_N (norm_nonneg _) hrho0.le
        _ = (2 * rhoHat) * ‖eN‖ := by ring
    have hsum_quad : ‖e‖ ^ 2 + ‖eR‖ ^ 2 / ‖eN‖ ≤ (2 * rhoHat + sigmaHat ^ 2) * ‖eN‖ := by
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_quad hc.le).trans (le_of_eq (by ring))
  have hTxI_eR : ‖(singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) eR‖ ≤
      (C_T + 1) * sigmaHat * ‖eN‖ := by
    have h1 : ‖singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E‖ ≤ C_T + 1 :=
      (norm_sub_le _ _).trans (add_le_add hT_norm ContinuousLinearMap.norm_id_le)
    calc ‖(singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) eR‖
        ≤ (C_T + 1) * ‖eR‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      _ ≤ (C_T + 1) * (sigmaHat * ‖eN‖) := mul_le_mul_of_nonneg_left heR_le (by positivity)
      _ = (C_T + 1) * sigmaHat * ‖eN‖ := by ring
  have hw_approx : ‖newtonStep f y - (-(1 / 2 : ℝ) • eN)‖ ≤ ε₀ * ‖eN‖ := by
    have hsplit : newtonStep f y - (-(1 / 2 : ℝ) • eN) =
        (newtonStep f y -
          (-(1 / 2 : ℝ) • eN +
            (singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) eR)) +
          (singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) eR := by abel
    rw [hsplit]
    calc ‖(newtonStep f y -
            (-(1 / 2 : ℝ) • eN +
              (singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) eR)) +
            (singularMixedOp f xStar y - ContinuousLinearMap.id ℝ E) eR‖
        ≤ c * (‖e‖ ^ 2 + ‖eR‖ ^ 2 / ‖eN‖) + (C_T + 1) * sigmaHat * ‖eN‖ :=
          (norm_add_le _ _).trans (add_le_add hw_exp hTxI_eR)
      _ ≤ ((C_T + 1) * sigmaHat + c * sigmaHat ^ 2 + 2 * c * rhoHat) * ‖eN‖ := by linarith
      _ ≤ ε₀ * ‖eN‖ := mul_le_mul_of_nonneg_right hε_bound heN_pos.le
  have hw_lower : ((1 / 2 : ℝ) - ε₀) * ‖eN‖ ≤ ‖newtonStep f y‖ := by
    have hrev := norm_sub_norm_le (-(1 / 2 : ℝ) • eN) (newtonStep f y)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonpos (by norm_num)] at hrev
    linarith
  have hw_upper : ‖newtonStep f y‖ ≤ ((1 / 2 : ℝ) + ε₀) * ‖eN‖ := by
    have htri : ‖newtonStep f y‖ ≤ ‖-(1 / 2 : ℝ) • eN‖ + ‖newtonStep f y - (-(1 / 2 : ℝ) • eN)‖ :=
      by simpa using norm_add_le (-(1 / 2 : ℝ) • eN) (newtonStep f y - (-(1 / 2 : ℝ) • eN))
    rw [norm_smul, Real.norm_of_nonpos (by norm_num)] at htri
    linarith
  have hw_Cw : ‖newtonStep f y‖ ≤ 2 * C_w * ‖eN‖ :=
    hw_norm.trans ((mul_le_mul_of_nonneg_left he_le_N hCw.le).trans (le_of_eq (by ring)))
  have hnext_approx : ‖newtonNext f y - xStar - (1 / 2 : ℝ) • eN‖ ≤ ε₀ * ‖eN‖ := by
    have hTx_eR : ‖singularMixedOp f xStar y eR‖ ≤ (C_T + 1) * sigmaHat * ‖eN‖ := by
      calc ‖singularMixedOp f xStar y eR‖
          ≤ C_T * ‖eR‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _))
        _ ≤ (C_T + 1) * (sigmaHat * ‖eN‖) := by gcongr; linarith
        _ = (C_T + 1) * sigmaHat * ‖eN‖ := by ring
    have hsplit : newtonNext f y - xStar - (1 / 2 : ℝ) • eN =
        (newtonNext f y - xStar - ((1 / 2 : ℝ) • eN + singularMixedOp f xStar y eR)) +
          singularMixedOp f xStar y eR := by abel
    rw [hsplit]
    calc ‖(newtonNext f y - xStar - ((1 / 2 : ℝ) • eN + singularMixedOp f xStar y eR)) +
            singularMixedOp f xStar y eR‖
        ≤ c * (‖e‖ ^ 2 + ‖eR‖ ^ 2 / ‖eN‖) + (C_T + 1) * sigmaHat * ‖eN‖ :=
          (norm_add_le _ _).trans (add_le_add hnext_exp hTx_eR)
      _ ≤ ((C_T + 1) * sigmaHat + c * sigmaHat ^ 2 + 2 * c * rhoHat) * ‖eN‖ := by linarith
      _ ≤ ε₀ * ‖eN‖ := mul_le_mul_of_nonneg_right hε_bound heN_pos.le
  have hproj_eN : nullProj A eN = eN := nullProj_nullProj A e
  have hnextN_approx : ‖nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN‖ ≤ ε₀ * ‖eN‖ := by
    rw [show nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN =
        nullProj A (newtonNext f y - xStar - (1 / 2 : ℝ) • eN) by
      simp only [map_sub, map_smul, hproj_eN]]
    exact (norm_nullProj_le A _).trans hnext_approx
  have hwN_approx : ‖nullProj A (newtonStep f y) - (-(1 / 2 : ℝ) • eN)‖ ≤ ε₀ * ‖eN‖ := by
    rw [show nullProj A (newtonStep f y) - (-(1 / 2 : ℝ) • eN) =
        nullProj A (newtonStep f y - (-(1 / 2 : ℝ) • eN)) by
      simp only [map_sub, map_smul, hproj_eN]]
    exact (norm_nullProj_le A _).trans hw_approx
  have hsum_approx :
      ‖nullProj A (newtonNext f y - xStar) + nullProj A (newtonStep f y)‖ ≤ 2 * ε₀ * ‖eN‖ := by
    have hsum_eq :
        (nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN) +
          (nullProj A (newtonStep f y) - (-(1 / 2 : ℝ) • eN)) =
        nullProj A (newtonNext f y - xStar) + nullProj A (newtonStep f y) := by
      set u1 := nullProj A (newtonNext f y - xStar)
      set u2 := nullProj A (newtonStep f y)
      module
    rw [← hsum_eq]
    calc ‖(nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN) +
            (nullProj A (newtonStep f y) - (-(1 / 2 : ℝ) • eN))‖
        ≤ ε₀ * ‖eN‖ + ε₀ * ‖eN‖ := (norm_add_le _ _).trans (add_le_add hnextN_approx hwN_approx)
      _ = 2 * ε₀ * ‖eN‖ := by ring
  have heN_abs : ‖eN‖ = |α| := (hφ₀_rep e).2
  have hα_abs_pos : 0 < |α| := heN_abs ▸ heN_pos
  have hhalf_α_pos : 0 < |(1 / 2 : ℝ) * α| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; positivity
  have hε_lt_half : ε₀ * |α| < |(1 / 2 : ℝ) * α| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    exact mul_lt_mul_of_pos_right hε_half hα_abs_pos
  have hβ_sub :
      |inner ℝ (nullProj A (newtonNext f y - xStar)) φ₀ - (1 / 2 : ℝ) * α| ≤ ε₀ * |α| := by
    rw [show inner ℝ (nullProj A (newtonNext f y - xStar)) φ₀ - (1 / 2 : ℝ) * α =
        inner ℝ (nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN) φ₀ by
      rw [inner_sub_left, inner_smul_left]; simp [α], ← heN_abs]
    calc |inner ℝ (nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN) φ₀|
        ≤ ‖nullProj A (newtonNext f y - xStar) - (1 / 2 : ℝ) • eN‖ * ‖φ₀‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (ε₀ * ‖eN‖) * 1 := mul_le_mul hnextN_approx hφ₀_norm.le (norm_nonneg _) (by positivity)
      _ = ε₀ * ‖eN‖ := mul_one _
  obtain ⟨hβ_sign, _, _⟩ := sign_preservation_of_abs_sub_le hβ_sub hhalf_α_pos hε_lt_half
  have hβ_α_pos : 0 < inner ℝ (nullProj A (newtonNext f y - xStar)) φ₀ * α := by
    have h1 : 0 < (inner ℝ (nullProj A (newtonNext f y - xStar)) φ₀ * α) * (1 / 2 : ℝ) := by
      linarith [show (inner ℝ (nullProj A (newtonNext f y - xStar)) φ₀ * α) * (1 / 2 : ℝ) =
        inner ℝ (nullProj A (newtonNext f y - xStar)) φ₀ * ((1 / 2 : ℝ) * α) by ring]
    exact pos_of_mul_pos_left h1 (by norm_num)
  have hω_sub :
      |(-inner ℝ (nullProj A (newtonStep f y)) φ₀) - (1 / 2 : ℝ) * α| ≤ ε₀ * |α| := by
    rw [show (-inner ℝ (nullProj A (newtonStep f y)) φ₀) - (1 / 2 : ℝ) * α =
        -inner ℝ (nullProj A (newtonStep f y) - (-(1 / 2 : ℝ) • eN)) φ₀ by
      rw [inner_sub_left, inner_smul_left]; simp [α]; ring, abs_neg, ← heN_abs]
    calc |inner ℝ (nullProj A (newtonStep f y) - (-(1 / 2 : ℝ) • eN)) φ₀|
        ≤ ‖nullProj A (newtonStep f y) - (-(1 / 2 : ℝ) • eN)‖ * ‖φ₀‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (ε₀ * ‖eN‖) * 1 := mul_le_mul hwN_approx hφ₀_norm.le (norm_nonneg _) (by positivity)
      _ = ε₀ * ‖eN‖ := mul_one _
  obtain ⟨hω_sign, hω_lo, _⟩ := sign_preservation_of_abs_sub_le hω_sub hhalf_α_pos hε_lt_half
  have hω_α_pos : 0 < (-inner ℝ (nullProj A (newtonStep f y)) φ₀) * α := by
    have h1 : 0 < ((-inner ℝ (nullProj A (newtonStep f y)) φ₀) * α) * (1 / 2 : ℝ) := by
      linarith [show ((-inner ℝ (nullProj A (newtonStep f y)) φ₀) * α) * (1 / 2 : ℝ) =
        (-inner ℝ (nullProj A (newtonStep f y)) φ₀) * ((1 / 2 : ℝ) * α) by ring]
    exact pos_of_mul_pos_left h1 (by norm_num)
  have hwN_lo : ((1 / 2 : ℝ) - ε₀) * ‖eN‖ ≤ ‖nullProj A (newtonStep f y)‖ := by
    have habs_half : |(1 / 2 : ℝ) * α| = (1 / 2 : ℝ) * ‖eN‖ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), heN_abs]
    rw [abs_neg, ← heN_abs] at hω_lo
    dsimp only [A] at hω_lo ⊢
    rw [(hφ₀_rep (newtonStep f y)).2, sub_mul]
    linarith
  exact ⟨heN_pos, he_le_N, hw_lower, hw_upper, hw_Cw, hnextN_approx, hsum_approx,
    hβ_α_pos, hω_α_pos, hwN_lo⟩

end PointwiseConeStepEstimates

section SafeguardedStepEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform bounds on `μ = λ^a * γ` for depth-1 adaptive `γ`-safeguarding when `w₂ ≠ 0`, `w₁ ≠ 0`,
and `0 < rHat < 1`. -/
lemma safeguarded_weight_bounds {rHat : ℝ} (hr0 : 0 < rHat) (hr1 : rHat < 1)
    {w₂ w₁ : E} (hw₂ : w₂ ≠ 0) (hw₁ : w₁ ≠ 0) :
    let γ := na1Gamma w₂ w₁
    let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
    let μ := lam * γ
    0 ≤ lam ∧ lam ≤ 1 ∧ μ < 1 ∧ 0 < 1 - μ ∧
    |μ| ≤ (1 - μ) * rHat * (‖w₂‖ / ‖w₁‖) ∧
    |μ| ≤ 1 / (1 - rHat) ∧
    |1 - μ| ≤ 1 / (1 - rHat) := by
  let γ := na1Gamma w₂ w₁
  let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
  let μ := lam * γ
  obtain ⟨hlam0, hlam1⟩ := adaptiveGammaSafeguardFactor_mem_Icc hr0 w₂ w₁ γ
  have hμ1 : μ < 1 := adaptiveGammaSafeguardFactor_mul_lt_one hr0 w₂ w₁ γ
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have habs_μ : |μ| ≤ (1 - μ) * rHat * (‖w₂‖ / ‖w₁‖) := by
    have hβ : adaptiveBeta rHat w₂ w₁ ≤ rHat * (‖w₂‖ / ‖w₁‖) :=
      (adaptiveBeta_le_mul rHat w₂ w₁).trans (by rw [stepNormRatio_apply])
    exact (abs_adaptiveGammaSafeguardFactor_mul_le hr0 w₂ w₁ γ).trans
      ((mul_le_mul_of_nonneg_left hβ h1μ.le).trans (le_of_eq (by ring)))
  have h1r_pos : 0 < 1 - rHat := sub_pos.mpr hr1
  have h1_le_inv : (1 : ℝ) ≤ 1 / (1 - rHat) := by rw [le_div_iff₀ h1r_pos]; linarith
  have hbounds_inv : |μ| ≤ 1 / (1 - rHat) ∧ |1 - μ| ≤ 1 / (1 - rHat) := by
    rcases le_or_gt 0 γ with hγ_nonneg | hγ_neg
    · have hμ_nonneg : 0 ≤ μ := mul_nonneg hlam0 hγ_nonneg
      rw [abs_of_nonneg hμ_nonneg, abs_of_pos h1μ]
      exact ⟨hμ1.le.trans h1_le_inv, (by linarith : 1 - μ ≤ 1).trans h1_le_inv⟩
    · have hdiff_ne : w₂ - w₁ ≠ 0 := fun h0 ↦ by simp [γ, na1Gamma_apply, h0] at hγ_neg
      have hnum_neg : inner ℝ (w₂ - w₁) w₂ < 0 := by
        dsimp only [γ] at hγ_neg
        rw [na1Gamma_apply,
          div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)), zero_mul] at hγ_neg
        exact hγ_neg
      rw [inner_sub_left, sub_lt_zero, real_inner_self_eq_norm_sq] at hnum_neg
      have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂
      have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
      have hlt_norm : ‖w₂‖ < ‖w₁‖ := by
        have hcs : ‖w₂‖ * ‖w₂‖ < ‖w₁‖ * ‖w₂‖ := by
          calc ‖w₂‖ * ‖w₂‖ = ‖w₂‖ ^ 2 := (sq _).symm
            _ < inner ℝ w₁ w₂ := hnum_neg
            _ ≤ |inner ℝ w₁ w₂| := le_abs_self _
            _ ≤ ‖w₁‖ * ‖w₂‖ := abs_real_inner_le_norm w₁ w₂
        exact lt_of_mul_lt_mul_right hcs hw₂_pos.le
      have hη : stepNormRatio w₂ w₁ < 1 := by
        rw [stepNormRatio_apply, div_lt_one hw₁_pos]; exact hlt_norm
      have hβ_le : adaptiveBeta rHat w₂ w₁ ≤ rHat :=
        (adaptiveBeta_le_mul rHat w₂ w₁).trans
          ((mul_le_mul_of_nonneg_left hη.le hr0.le).trans (mul_one _).le)
      have hμ_le : |μ| ≤ rHat / (1 - rHat) :=
        (lemma_gamma_bound_le hr0 hr1 hη γ).trans
          ((div_le_div_of_nonneg_left (adaptiveBeta_nonneg hr0.le w₂ w₁) h1r_pos
              (by linarith)).trans
            (div_le_div_of_nonneg_right hβ_le h1r_pos.le))
      have hμ_nonpos : μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0 hγ_neg.le
      rw [abs_of_nonpos hμ_nonpos] at hμ_le
      have h1μ_le : 1 - μ ≤ 1 / (1 - rHat) := by
        have heq : 1 + rHat / (1 - rHat) = 1 / (1 - rHat) := by
          field_simp [h1r_pos.ne']; ring
        linarith
      rw [abs_of_nonpos hμ_nonpos, abs_of_pos h1μ]
      exact ⟨by linarith, h1μ_le⟩
  exact ⟨hlam0, hlam1, hμ1, h1μ, habs_μ, hbounds_inv.1, hbounds_inv.2⟩

private lemma safeguarded_dampedOptGain_lower {P : E →L[ℝ] E} {φ₀ w₂ w₁ : E}
    (hφ₀_rep : ∀ v : E, P v = (inner ℝ (P v) φ₀) • φ₀ ∧ ‖P v‖ = |inner ℝ (P v) φ₀|)
    (hP_le : ∀ v : E, ‖P v‖ ≤ ‖v‖)
    {rHat ε₀ lam γ e₂N : ℝ}
    (hε_eighth : ε₀ ≤ 1 / 8)
    (hw₂_ne : w₂ ≠ 0) (hw₁_ne : w₁ ≠ 0)
    (h1μ_pos : 0 < 1 - lam * γ)
    (habs_μ : |lam * γ| ≤ (1 - lam * γ) * rHat * (‖w₂‖ / ‖w₁‖))
    (he₂N_nonneg : 0 ≤ e₂N)
    (hw₂_hi : ‖w₂‖ ≤ (1 / 2 + ε₀) * e₂N)
    (hw₂N_lo : (1 / 2 - ε₀) * e₂N ≤ ‖P w₂‖)
    (hω_prod : 0 < inner ℝ (P w₂) φ₀ * inner ℝ (P w₁) φ₀) :
    min (1 - rHat) (1 / 2) * (1 - lam * γ) ≤ dampedOptGain w₂ w₁ lam γ := by
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  rw [dampedOptGain_apply, le_div_iff₀ hw₂_pos]
  have hcomb_eq : w₂ - (lam * γ) • (w₂ - w₁) = (1 - lam * γ) • w₂ + (lam * γ) • w₁ := by module
  rcases le_or_gt 0 (lam * γ) with hμ_nonneg | hμ_neg
  · set ω₂ := inner ℝ (P w₂) φ₀ with hω₂_def
    set ω₁ := inner ℝ (P w₁) φ₀ with hω₁_def
    have hproj_comb :
        inner ℝ (P (w₂ - (lam * γ) • (w₂ - w₁))) φ₀ = (1 - lam * γ) * ω₂ + (lam * γ) * ω₁ := by
      rw [hcomb_eq, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
      simp [← hω₂_def, ← hω₁_def]
    obtain ⟨_, habs_ω⟩ := same_sign_sum_bounds hω_prod h1μ_pos.le hμ_nonneg (by linarith)
    have hw₂N_ge_w₂ : (1 / 2 : ℝ) * ‖w₂‖ ≤ ‖P w₂‖ := by
      calc (1 / 2 : ℝ) * ‖w₂‖ ≤ (1 / 2 : ℝ) * ((1 / 2 + ε₀) * e₂N) :=
            mul_le_mul_of_nonneg_left hw₂_hi (by norm_num)
        _ ≤ (1 / 2 - ε₀) * e₂N := by nlinarith [he₂N_nonneg]
        _ ≤ ‖P w₂‖ := hw₂N_lo
    calc min (1 - rHat) (1 / 2) * (1 - lam * γ) * ‖w₂‖
        = min (1 - rHat) (1 / 2) * ((1 - lam * γ) * ‖w₂‖) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 - lam * γ) * ‖w₂‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (1 - lam * γ) * ((1 / 2 : ℝ) * ‖w₂‖) := by ring
      _ ≤ (1 - lam * γ) * |ω₂| := by
          rw [(hφ₀_rep w₂).2.symm]; exact mul_le_mul_of_nonneg_left hw₂N_ge_w₂ h1μ_pos.le
      _ ≤ (1 - lam * γ) * |ω₂| + (lam * γ) * |ω₁| := by
          linarith [mul_nonneg hμ_nonneg (abs_nonneg ω₁)]
      _ = ‖P (w₂ - (lam * γ) • (w₂ - w₁))‖ := by
          rw [(hφ₀_rep (w₂ - (lam * γ) • (w₂ - w₁))).2, hproj_comb, habs_ω]
      _ ≤ ‖w₂ - (lam * γ) • (w₂ - w₁)‖ := hP_le _
  · have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
    have habs_μ_w₁ : |lam * γ| * ‖w₁‖ ≤ (1 - lam * γ) * rHat * ‖w₂‖ := by
      calc |lam * γ| * ‖w₁‖ ≤ ((1 - lam * γ) * rHat * (‖w₂‖ / ‖w₁‖)) * ‖w₁‖ :=
            mul_le_mul_of_nonneg_right habs_μ hw₁_pos.le
        _ = (1 - lam * γ) * rHat * ‖w₂‖ := by field_simp [hw₁_pos.ne']
    have hrev : (1 - lam * γ) * ‖w₂‖ - |lam * γ| * ‖w₁‖ ≤ ‖w₂ - (lam * γ) • (w₂ - w₁)‖ := by
      have h1 := norm_sub_norm_le ((1 - lam * γ) • w₂) (-(lam * γ) • w₁)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1μ_pos.le, Real.norm_eq_abs, abs_neg] at h1
      convert h1 using 2
      rw [hcomb_eq]
      module
    calc min (1 - rHat) (1 / 2) * (1 - lam * γ) * ‖w₂‖
        = min (1 - rHat) (1 / 2) * ((1 - lam * γ) * ‖w₂‖) := by ring
      _ ≤ (1 - rHat) * ((1 - lam * γ) * ‖w₂‖) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (1 - lam * γ) * ‖w₂‖ - (1 - lam * γ) * rHat * ‖w₂‖ := by ring
      _ ≤ (1 - lam * γ) * ‖w₂‖ - |lam * γ| * ‖w₁‖ := by linarith
      _ ≤ ‖w₂ - (lam * γ) • (w₂ - w₁)‖ := hrev

private lemma safeguarded_two_step_null_contr [FiniteDimensional ℝ E] {f : E → E} {xStar : E}
    {rHat ε₀ lam γ : ℝ}
    (hr1 : rHat < 1) (hε0 : 0 < ε₀)
    (hε_κ : ε₀ + 6 * ε₀ / min (1 - rHat) (1 / 2) ≤ 1 / 4)
    {x₂ x₁ x₃ : E}
    (hx₃_split : x₃ - xStar =
      (1 - lam * γ) • (newtonNext f x₂ - xStar) + (lam * γ) • (newtonNext f x₁ - xStar))
    (h1μ_pos : 0 < 1 - lam * γ)
    (hw₂_ne : newtonStep f x₂ ≠ 0)
    (hw₂_hi : ‖newtonStep f x₂‖ ≤ (1 / 2 + ε₀) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖)
    (hsum₂ : ‖nullProj (fderiv ℝ f xStar) (newtonNext f x₂ - xStar) +
        nullProj (fderiv ℝ f xStar) (newtonStep f x₂)‖ ≤
      2 * ε₀ * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖)
    (hsum₁ : ‖nullProj (fderiv ℝ f xStar) (newtonNext f x₁ - xStar) +
        nullProj (fderiv ℝ f xStar) (newtonStep f x₁)‖ ≤
      2 * ε₀ * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖)
    (habs_μ_eN : |lam * γ| * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ ≤
      2 * (1 - lam * γ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖)
    (hθ_lower : min (1 - rHat) (1 / 2) * (1 - lam * γ) ≤
      dampedOptGain (newtonStep f x₂) (newtonStep f x₁) lam γ) :
    ‖nullProj (fderiv ℝ f xStar) (x₃ - xStar)‖ ≤
      (3 / 4 : ℝ) * dampedOptGain (newtonStep f x₂) (newtonStep f x₁) lam γ *
        ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ := by
  let A := fderiv ℝ f xStar
  let w₂ := newtonStep f x₂
  let w₁ := newtonStep f x₁
  let μ := lam * γ
  let c_θ := min (1 - rHat) (1 / 2)
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  have h1μ_nonneg : 0 ≤ 1 - μ := h1μ_pos.le
  have hsplit_N : nullProj A (x₃ - xStar) =
      -nullProj A (w₂ - μ • (w₂ - w₁)) +
        ((1 - μ) • (nullProj A (newtonNext f x₂ - xStar) + nullProj A w₂) +
          μ • (nullProj A (newtonNext f x₁ - xStar) + nullProj A w₁)) := by
    rw [hx₃_split]
    have hcomb_eq : w₂ - μ • (w₂ - w₁) = (1 - μ) • w₂ + μ • w₁ := by module
    rw [hcomb_eq]; simp only [map_add, map_smul]; module
  have hmain_term : ‖-nullProj A (w₂ - μ • (w₂ - w₁))‖ ≤
      (1 / 2 + ε₀) * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x₂ - xStar)‖ := by
    rw [norm_neg, dampedOptGain_apply]
    calc ‖nullProj A (w₂ - μ • (w₂ - w₁))‖
        ≤ ‖w₂ - μ • (w₂ - w₁)‖ := norm_nullProj_le A _
      _ = (‖w₂ - μ • (w₂ - w₁)‖ / ‖w₂‖) * ‖w₂‖ := by field_simp [hw₂_pos.ne']
      _ ≤ (‖w₂ - μ • (w₂ - w₁)‖ / ‖w₂‖) * ((1 / 2 + ε₀) * ‖nullProj A (x₂ - xStar)‖) :=
          mul_le_mul_of_nonneg_left hw₂_hi (by positivity)
      _ = (1 / 2 + ε₀) * (‖w₂ - μ • (w₂ - w₁)‖ / ‖w₂‖) * ‖nullProj A (x₂ - xStar)‖ := by ring
  have hcθ_pos : 0 < c_θ := lt_min (sub_pos.mpr hr1) (by norm_num)
  have hθ_nonneg : 0 ≤ dampedOptGain w₂ w₁ lam γ :=
    le_trans (mul_nonneg hcθ_pos.le h1μ_nonneg) hθ_lower
  have herr_term :
      ‖(1 - μ) • (nullProj A (newtonNext f x₂ - xStar) + nullProj A w₂) +
          μ • (nullProj A (newtonNext f x₁ - xStar) + nullProj A w₁)‖ ≤
        (6 * ε₀ / c_θ) * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x₂ - xStar)‖ := by
    have h12 : (1 - μ) * ‖nullProj A (newtonNext f x₂ - xStar) + nullProj A w₂‖ +
          |μ| * ‖nullProj A (newtonNext f x₁ - xStar) + nullProj A w₁‖ ≤
        (1 - μ) * (2 * ε₀ * ‖nullProj A (x₂ - xStar)‖) +
          |μ| * (2 * ε₀ * ‖nullProj A (x₁ - xStar)‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum₂ h1μ_nonneg)
        (mul_le_mul_of_nonneg_left hsum₁ (abs_nonneg _))
    calc ‖(1 - μ) • (nullProj A (newtonNext f x₂ - xStar) + nullProj A w₂) +
            μ • (nullProj A (newtonNext f x₁ - xStar) + nullProj A w₁)‖
        ≤ |1 - μ| * ‖nullProj A (newtonNext f x₂ - xStar) + nullProj A w₂‖ +
            |μ| * ‖nullProj A (newtonNext f x₁ - xStar) + nullProj A w₁‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]
          · rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 - μ) * (2 * ε₀ * ‖nullProj A (x₂ - xStar)‖) +
            |μ| * (2 * ε₀ * ‖nullProj A (x₁ - xStar)‖) := by
          rw [abs_of_pos h1μ_pos]; exact h12
      _ = 2 * ε₀ * (1 - μ) * ‖nullProj A (x₂ - xStar)‖ +
            2 * ε₀ * (|μ| * ‖nullProj A (x₁ - xStar)‖) := by ring
      _ ≤ 2 * ε₀ * (1 - μ) * ‖nullProj A (x₂ - xStar)‖ +
            2 * ε₀ * (2 * (1 - μ) * ‖nullProj A (x₂ - xStar)‖) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left habs_μ_eN (by linarith only [hε0] : (0 : ℝ) ≤ 2 * ε₀))
      _ = (6 * ε₀ / c_θ) * (c_θ * (1 - μ)) * ‖nullProj A (x₂ - xStar)‖ := by
          field_simp [hcθ_pos.ne']; ring
      _ ≤ (6 * ε₀ / c_θ) * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x₂ - xStar)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hθ_lower (by positivity)) (norm_nonneg _)
  rw [hsplit_N]
  calc ‖-nullProj A (w₂ - μ • (w₂ - w₁)) +
          ((1 - μ) • (nullProj A (newtonNext f x₂ - xStar) + nullProj A w₂) +
            μ • (nullProj A (newtonNext f x₁ - xStar) + nullProj A w₁))‖
      ≤ (1 / 2 + (ε₀ + 6 * ε₀ / c_θ)) * dampedOptGain w₂ w₁ lam γ *
          ‖nullProj A (x₂ - xStar)‖ := by
        linarith [(norm_add_le _ _).trans (add_le_add hmain_term herr_term)]
    _ ≤ (3 / 4 : ℝ) * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x₂ - xStar)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hε_κ]) hθ_nonneg) (norm_nonneg _)

private lemma safeguarded_two_step_cone_ratio [FiniteDimensional ℝ E] {f : E → E} {xStar : E}
    {rHat C_R C_w ε₀ μ : ℝ}
    (hr1 : rHat < 1) (hCR : 0 < C_R) (hCw : 0 < C_w)
    (hε_eighth : ε₀ ≤ 1 / 8)
    {x₂ x₁ x₃ : E}
    (hx₃_split : x₃ - xStar =
      (1 - μ) • (newtonNext f x₂ - xStar) + μ • (newtonNext f x₁ - xStar))
    (h1μ_pos : 0 < 1 - μ)
    (habs_μ : |μ| ≤ (1 - μ) * rHat * (‖newtonStep f x₂‖ / ‖newtonStep f x₁‖))
    (he₂N_pos : 0 < ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖)
    (he₁N_pos : 0 < ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖)
    (he₂_le_N : ‖x₂ - xStar‖ ≤ 2 * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖)
    (he₁_le_N : ‖x₁ - xStar‖ ≤ 2 * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖)
    (hw₁_ne : newtonStep f x₁ ≠ 0)
    (hw₁_lo : (1 / 2 - ε₀) * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ ≤ ‖newtonStep f x₁‖)
    (hw₂_Cw : ‖newtonStep f x₂‖ ≤ 2 * C_w * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖)
    (hnext₂_R : ‖rangeProj (fderiv ℝ f xStar) (newtonNext f x₂ - xStar)‖ ≤ C_R * ‖x₂ - xStar‖ ^ 2)
    (hnext₁_R : ‖rangeProj (fderiv ℝ f xStar) (newtonNext f x₁ - xStar)‖ ≤ C_R * ‖x₁ - xStar‖ ^ 2)
    (he₃N_lower :
      ((1 - (1 + rHat) / 2) / 4) * (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ ≤
        ‖nullProj (fderiv ℝ f xStar) (x₃ - xStar)‖) :
    coneRatio (fderiv ℝ f xStar) (x₃ - xStar) ≤
      (16 * C_R * (1 + 8 * C_w) / (1 - (1 + rHat) / 2)) * max ‖x₂ - xStar‖ ‖x₁ - xStar‖ := by
  let q := (1 + rHat) / 2
  let K_σ := 16 * C_R * (1 + 8 * C_w) / (1 - q)
  have hq1 : q < 1 := by dsimp [q]; linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have habs_μ_Cw : |μ| * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ ≤
      8 * C_w * (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ := by
    have hw₁_ge : (1 / 4 : ℝ) * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ ≤ ‖newtonStep f x₁‖ :=
      (mul_le_mul_of_nonneg_right (by linarith : (1 / 4 : ℝ) ≤ 1 / 2 - ε₀)
        he₁N_pos.le).trans hw₁_lo
    have hrat : ‖newtonStep f x₂‖ / ‖newtonStep f x₁‖ ≤ 8 * C_w *
        (‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ /
          ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (norm_pos_iff.mpr hw₁_ne) he₁N_pos]
      calc ‖newtonStep f x₂‖ * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖
          ≤ (2 * C_w * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖) *
              ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ :=
            mul_le_mul_of_nonneg_right hw₂_Cw (norm_nonneg _)
        _ = 8 * C_w * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
              ((1 / 4 : ℝ) * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖) := by ring
        _ ≤ 8 * C_w * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ * ‖newtonStep f x₁‖ :=
            mul_le_mul_of_nonneg_left hw₁_ge (by positivity)
    have he₁N_ne : ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ ≠ 0 := he₁N_pos.ne'
    have h1 : (1 - μ) * rHat * (‖newtonStep f x₂‖ / ‖newtonStep f x₁‖) ≤
        (1 - μ) * 1 * (8 * C_w *
          (‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ /
            ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr1.le h1μ_pos.le) hrat
        (by positivity) (by positivity)
    calc |μ| * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖
        ≤ ((1 - μ) * rHat * (‖newtonStep f x₂‖ / ‖newtonStep f x₁‖)) *
            ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ :=
          mul_le_mul_of_nonneg_right habs_μ (norm_nonneg _)
      _ ≤ ((1 - μ) * 1 * (8 * C_w *
            (‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ /
              ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖))) *
            ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 8 * C_w * (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ := by
          field_simp [he₁N_ne]
  have hR_factor : ‖rangeProj (fderiv ℝ f xStar) (x₃ - xStar)‖ ≤
      (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
        (4 * C_R * (1 + 8 * C_w) * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) := by
    have hmax0 : 0 ≤ max ‖x₂ - xStar‖ ‖x₁ - xStar‖ := le_max_of_le_left (norm_nonneg _)
    have hterm1 : |1 - μ| * (C_R * ‖x₂ - xStar‖ ^ 2) ≤
        (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
          (4 * C_R * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) := by
      rw [abs_of_pos h1μ_pos, sq]
      have hx₂_sq : ‖x₂ - xStar‖ * ‖x₂ - xStar‖ ≤
          (2 * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖) * max ‖x₂ - xStar‖ ‖x₁ - xStar‖ :=
        mul_le_mul he₂_le_N (le_max_left _ _) (norm_nonneg _) (by positivity)
      calc (1 - μ) * (C_R * (‖x₂ - xStar‖ * ‖x₂ - xStar‖))
          ≤ (1 - μ) * (C_R * ((2 * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖) *
              max ‖x₂ - xStar‖ ‖x₁ - xStar‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx₂_sq hCR.le) h1μ_pos.le
        _ = 2 * ((1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
              (C_R * max ‖x₂ - xStar‖ ‖x₁ - xStar‖)) := by ring
        _ ≤ 4 * ((1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
              (C_R * max ‖x₂ - xStar‖ ‖x₁ - xStar‖)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
              (4 * C_R * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) := by ring
    have hterm2 : |μ| * (C_R * ‖x₁ - xStar‖ ^ 2) ≤
        (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
          (32 * C_R * C_w * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) := by
      rw [sq]
      have hx₁_sq : ‖x₁ - xStar‖ * ‖x₁ - xStar‖ ≤
          (2 * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖) * max ‖x₂ - xStar‖ ‖x₁ - xStar‖ :=
        mul_le_mul he₁_le_N (le_max_right _ _) (norm_nonneg _) (by positivity)
      calc |μ| * (C_R * (‖x₁ - xStar‖ * ‖x₁ - xStar‖))
          ≤ |μ| * (C_R * ((2 * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖) *
              max ‖x₂ - xStar‖ ‖x₁ - xStar‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx₁_sq hCR.le) (abs_nonneg _)
        _ = 2 * C_R * (|μ| * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖) *
              max ‖x₂ - xStar‖ ‖x₁ - xStar‖ := by ring
        _ ≤ 2 * C_R * (8 * C_w * (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖) *
              max ‖x₂ - xStar‖ ‖x₁ - xStar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left habs_μ_Cw (by positivity)) hmax0
        _ = 16 * ((1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
              (C_R * C_w * max ‖x₂ - xStar‖ ‖x₁ - xStar‖)) := by ring
        _ ≤ 32 * ((1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
              (C_R * C_w * max ‖x₂ - xStar‖ ‖x₁ - xStar‖)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
              (32 * C_R * C_w * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) := by ring
    rw [hx₃_split, map_add, map_smul, map_smul]
    calc ‖(1 - μ) • rangeProj (fderiv ℝ f xStar) (newtonNext f x₂ - xStar) +
            μ • rangeProj (fderiv ℝ f xStar) (newtonNext f x₁ - xStar)‖
        ≤ |1 - μ| * (C_R * ‖x₂ - xStar‖ ^ 2) + |μ| * (C_R * ‖x₁ - xStar‖ ^ 2) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]; gcongr
          · rw [norm_smul, Real.norm_eq_abs]; gcongr
      _ ≤ (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
            (4 * C_R * (1 + 8 * C_w) * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) := by linarith
  have he₃N_pos : 0 < ‖nullProj (fderiv ℝ f xStar) (x₃ - xStar)‖ :=
    lt_of_lt_of_le (mul_pos (mul_pos (div_pos h1q (by norm_num)) h1μ_pos) he₂N_pos) he₃N_lower
  rw [coneRatio_apply, div_le_iff₀ he₃N_pos]
  calc ‖rangeProj (fderiv ℝ f xStar) (x₃ - xStar)‖
      ≤ (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ *
          (4 * C_R * (1 + 8 * C_w) * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) := hR_factor
    _ = (K_σ * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) *
          (((1 - q) / 4) * (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖) := by
        dsimp [K_σ]; field_simp [h1q.ne']; ring
    _ ≤ (K_σ * max ‖x₂ - xStar‖ ‖x₁ - xStar‖) * ‖nullProj (fderiv ℝ f xStar) (x₃ - xStar)‖ :=
        mul_le_mul_of_nonneg_left he₃N_lower
          (mul_nonneg (by positivity) (le_max_of_le_left (norm_nonneg _)))

private lemma safeguarded_two_step_null_lower {P : E →L[ℝ] E} {φ₀ e₂ e₁ n₂ n₁ e₃ : E}
    (hφ₀_rep : ∀ v : E, P v = (inner ℝ (P v) φ₀) • φ₀ ∧ ‖P v‖ = |inner ℝ (P v) φ₀|)
    {rHat ε₀ μ w₂_norm w₁_norm : ℝ}
    (hr0 : 0 < rHat) (hr1 : rHat < 1) (hε0 : 0 < ε₀) (hε_eighth : ε₀ ≤ 1 / 8)
    (hε_q : rHat * ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2 ≤ (1 + rHat) / 2)
    (he₃_split : e₃ = (1 - μ) • n₂ + μ • n₁)
    (h1μ_pos : 0 < 1 - μ)
    (habs_μ : |μ| ≤ (1 - μ) * rHat * (w₂_norm / w₁_norm))
    (he₁N_pos : 0 < ‖P e₁‖)
    (hw₁_pos : 0 < w₁_norm)
    (hw₁_lo : (1 / 2 - ε₀) * ‖P e₁‖ ≤ w₁_norm)
    (hw₂_hi : w₂_norm ≤ (1 / 2 + ε₀) * ‖P e₂‖)
    (hβ₂_approx : ‖P n₂ - (1 / 2 : ℝ) • P e₂‖ ≤ ε₀ * ‖P e₂‖)
    (hβ₁_approx : ‖P n₁ - (1 / 2 : ℝ) • P e₁‖ ≤ ε₀ * ‖P e₁‖)
    (halign : 0 < inner ℝ (P e₂) φ₀ * inner ℝ (P e₁) φ₀)
    (hβ₂_sign : 0 < inner ℝ (P n₂) φ₀ * inner ℝ (P e₂) φ₀)
    (hβ₁_sign : 0 < inner ℝ (P n₁) φ₀ * inner ℝ (P e₁) φ₀) :
    0 < inner ℝ (P e₃) φ₀ * inner ℝ (P e₂) φ₀ ∧
    ((1 - (1 + rHat) / 2) / 4) * (1 - μ) * ‖P e₂‖ ≤ ‖P e₃‖ := by
  have hhalf_lo : 0 < (1 / 2 : ℝ) - ε₀ := by linarith only [hε_eighth]
  have hratio_le : w₂_norm / w₁_norm ≤
      ((1 / 2 + ε₀) / (1 / 2 - ε₀)) * (‖P e₂‖ / ‖P e₁‖) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hw₁_pos (mul_pos hhalf_lo he₁N_pos)]
    calc w₂_norm * ((1 / 2 - ε₀) * ‖P e₁‖)
        ≤ ((1 / 2 + ε₀) * ‖P e₂‖) * ((1 / 2 - ε₀) * ‖P e₁‖) := by gcongr
      _ ≤ ((1 / 2 + ε₀) * ‖P e₂‖) * w₁_norm := by gcongr
  let α₂ := inner ℝ (P e₂) φ₀
  let α₁ := inner ℝ (P e₁) φ₀
  let β₂ := inner ℝ (P n₂) φ₀
  let β₁ := inner ℝ (P n₁) φ₀
  let q := (1 + rHat) / 2
  have hβ_prod_pos : 0 < β₂ * β₁ := by
    have h1 : 0 < (β₂ * α₂) * (β₁ * α₁) := mul_pos hβ₂_sign hβ₁_sign
    rw [show (β₂ * α₂) * (β₁ * α₁) = (β₂ * β₁) * (α₂ * α₁) by ring] at h1
    exact pos_of_mul_pos_left h1 halign.le
  have hβ₃_eq : inner ℝ (P e₃) φ₀ = (1 - μ) * β₂ + μ * β₁ := by
    rw [he₃_split, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left]
    simp [β₂, β₁]
  have hq0 : 0 ≤ q := by dsimp [q]; linarith only [hr0]
  have hq1 : q < 1 := by dsimp [q]; linarith only [hr1]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hβ₂_ge : (1 / 2 - ε₀) * ‖P e₂‖ ≤ |β₂| := by
    rw [(hφ₀_rep n₂).2.symm]
    have hrev := norm_sub_norm_le ((1 / 2 : ℝ) • P e₂) (P n₂)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by norm_num)] at hrev
    linarith only [hrev, hβ₂_approx]
  have hβ₁_le : |β₁| ≤ (1 / 2 + ε₀) * ‖P e₁‖ := by
    rw [(hφ₀_rep n₁).2.symm]
    have htri : ‖P n₁‖ ≤ ‖(1 / 2 : ℝ) • P e₁‖ + ‖P n₁ - (1 / 2 : ℝ) • P e₁‖ := by
      simpa using norm_add_le ((1 / 2 : ℝ) • P e₁) (P n₁ - (1 / 2 : ℝ) • P e₁)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    linarith only [htri, hβ₁_approx]
  obtain ⟨hβ₃_sign, he₃N_lower⟩ :
      0 < inner ℝ (P e₃) φ₀ * β₂ ∧ ((1 - q) / 4) * (1 - μ) * ‖P e₂‖ ≤ ‖P e₃‖ := by
    rw [(hφ₀_rep e₃).2, hβ₃_eq]
    rcases le_or_gt 0 μ with hμ_nonneg | hμ_neg
    · obtain ⟨hs, habs⟩ := same_sign_sum_bounds hβ_prod_pos h1μ_pos.le hμ_nonneg (by linarith)
      refine ⟨hs, ?_⟩
      rw [habs]
      have hq_quarter : (1 - q) / 4 ≤ 1 / 2 - ε₀ := by linarith only [hq0, hε_eighth]
      calc ((1 - q) / 4) * (1 - μ) * ‖P e₂‖
          = (1 - μ) * (((1 - q) / 4) * ‖P e₂‖) := by ring
        _ ≤ (1 - μ) * ((1 / 2 - ε₀) * ‖P e₂‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hq_quarter (norm_nonneg _)) h1μ_pos.le
        _ ≤ (1 - μ) * |β₂| := mul_le_mul_of_nonneg_left hβ₂_ge h1μ_pos.le
        _ ≤ (1 - μ) * |β₂| + μ * |β₁| :=
            by linarith only [mul_nonneg hμ_nonneg (abs_nonneg β₁)]
    · have habs_μ_neg : |μ| = -μ := abs_of_neg hμ_neg
      have he₁N_ne : ‖P e₁‖ ≠ 0 := he₁N_pos.ne'
      have hμ_step : |μ| ≤
          (1 - μ) * rHat * (((1 / 2 + ε₀) / (1 / 2 - ε₀)) * (‖P e₂‖ / ‖P e₁‖)) :=
        habs_μ.trans (mul_le_mul_of_nonneg_left hratio_le (by positivity))
      have hdom : (-μ) * |β₁| ≤ q * ((1 - μ) * |β₂|) := by
        calc (-μ) * |β₁|
            ≤ (-μ) * ((1 / 2 + ε₀) * ‖P e₁‖) :=
              mul_le_mul_of_nonneg_left hβ₁_le (by linarith only [hμ_neg])
          _ = |μ| * (1 / 2 + ε₀) * ‖P e₁‖ := by rw [habs_μ_neg]; ring
          _ ≤ ((1 - μ) * rHat * (((1 / 2 + ε₀) / (1 / 2 - ε₀)) * (‖P e₂‖ / ‖P e₁‖))) *
                (1 / 2 + ε₀) * ‖P e₁‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hμ_step (by positivity)) (norm_nonneg _)
          _ = (1 - μ) * (rHat * ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2) *
                ((1 / 2 - ε₀) * ‖P e₂‖) := by
              field_simp [he₁N_ne, hhalf_lo.ne']
          _ ≤ (1 - μ) * q * |β₂| :=
              mul_le_mul (mul_le_mul_of_nonneg_left hε_q h1μ_pos.le) hβ₂_ge
                (by positivity) (by positivity)
          _ = q * ((1 - μ) * |β₂|) := by ring
      rw [show (1 - μ) * β₂ + μ * β₁ = (1 - μ) * β₂ - (-μ) * β₁ by ring]
      obtain ⟨hs, hmag⟩ :=
        opp_sign_dom_bounds hβ_prod_pos h1μ_pos (by linarith only [hμ_neg]) hq0 hq1 hdom
      refine ⟨hs, ?_⟩
      have hq4 : (1 - q) / 4 ≤ (1 - q) * (1 / 2 - ε₀) := by nlinarith only [h1q, hε_eighth]
      calc ((1 - q) / 4) * (1 - μ) * ‖P e₂‖
          = (1 - μ) * (((1 - q) / 4) * ‖P e₂‖) := by ring
        _ ≤ (1 - μ) * ((1 - q) * ((1 / 2 - ε₀) * ‖P e₂‖)) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hq4 (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
              h1μ_pos.le
        _ = (1 - q) * ((1 - μ) * ((1 / 2 - ε₀) * ‖P e₂‖)) := by ring
        _ ≤ (1 - q) * ((1 - μ) * |β₂|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ₂_ge h1μ_pos.le) h1q.le
        _ ≤ |(1 - μ) * β₂ - (-μ) * β₁| := hmag
  have hα₃_sign : 0 < inner ℝ (P e₃) φ₀ * α₂ := by
    have h1 : 0 < (inner ℝ (P e₃) φ₀ * β₂) * (β₂ * α₂) := mul_pos hβ₃_sign hβ₂_sign
    rw [show (inner ℝ (P e₃) φ₀ * β₂) * (β₂ * α₂) =
        (inner ℝ (P e₃) φ₀ * α₂) * β₂ ^ 2 by ring] at h1
    exact pos_of_mul_pos_left h1 (sq_nonneg _)
  exact ⟨hα₃_sign, he₃N_lower⟩

/-- One safeguarded Newton-Anderson step `x₃ = adaptiveGammaSafeguardStep rHat x₂ x₁ w₂ w₁ γ`
from two aligned cone points preserves null-space orientation, contracts `P_N e`, satisfies the
quadratic range estimate (`\label{range-bd-main-chap3}`), and bounds `coneRatio A (x₃ - x*)`. -/
lemma safeguarded_two_step_bounds [FiniteDimensional ℝ E] {f : E → E} {xStar φ₀ : E}
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hφ₀_norm : ‖φ₀‖ = 1)
    (hφ₀_rep : ∀ v : E,
      nullProj (fderiv ℝ f xStar) v = (inner ℝ (nullProj (fderiv ℝ f xStar) v) φ₀) • φ₀ ∧
      ‖nullProj (fderiv ℝ f xStar) v‖ = |inner ℝ (nullProj (fderiv ℝ f xStar) v) φ₀|)
    {rHat C_T C_R C_w c rhoHat sigmaHat ε₀ : ℝ}
    (hr0 : 0 < rHat) (hr1 : rHat < 1)
    (hCT : 0 < C_T) (hCR : 0 < C_R) (hCw : 0 < C_w) (hc : 0 < c)
    (hrho0 : 0 < rhoHat) (hsigma0 : 0 < sigmaHat) (hsigma1 : sigmaHat ≤ 1)
    (hε0 : 0 < ε₀) (hε_eighth : ε₀ ≤ 1 / 8)
    (hε_q : rHat * ((1 / 2 + ε₀) / (1 / 2 - ε₀)) ^ 2 ≤ (1 + rHat) / 2)
    (hε_κ : ε₀ + 6 * ε₀ / min (1 - rHat) (1 / 2) ≤ 1 / 4)
    (hε_bound : (C_T + 1) * sigmaHat + c * sigmaHat ^ 2 + 2 * c * rhoHat ≤ ε₀)
    {x₂ x₁ : E}
    (hx₂ : x₂ ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat)
    (hx₁ : x₁ ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat)
    (halign : 0 < inner ℝ (nullProj (fderiv ℝ f xStar) (x₂ - xStar)) φ₀ *
      inner ℝ (nullProj (fderiv ℝ f xStar) (x₁ - xStar)) φ₀)
    (hexp₂ : HasConeStepExpansion f xStar C_T C_R C_w c x₂)
    (hexp₁ : HasConeStepExpansion f xStar C_T C_R C_w c x₁) :
    let A := fderiv ℝ f xStar
    let w₂ := newtonStep f x₂
    let w₁ := newtonStep f x₁
    let γ := na1Gamma w₂ w₁
    let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
    let x₃ := adaptiveGammaSafeguardStep rHat x₂ x₁ w₂ w₁ γ
    let q := (1 + rHat) / 2
    let K_σ := 16 * C_R * (1 + 8 * C_w) / (1 - q)
    ‖rangeProj A (x₃ - xStar)‖ ≤
      (2 * C_R) * max (|1 - lam * γ| * ‖x₂ - xStar‖ ^ 2) (|lam * γ| * ‖x₁ - xStar‖ ^ 2) ∧
    0 < inner ℝ (nullProj A (x₃ - xStar)) φ₀ * inner ℝ (nullProj A (x₂ - xStar)) φ₀ ∧
    ‖nullProj A (x₃ - xStar)‖ ≤
      (3 / 4 : ℝ) * dampedOptGain w₂ w₁ lam γ * ‖nullProj A (x₂ - xStar)‖ ∧
    coneRatio A (x₃ - xStar) ≤ K_σ * max ‖x₂ - xStar‖ ‖x₁ - xStar‖ := by
  dsimp only
  have hε_half : ε₀ < 1 / 2 := by linarith only [hε_eighth]
  obtain ⟨he₂N_pos, he₂_le_N, hw₂_lo, hw₂_hi, hw₂_Cw, hβ₂_approx, hsum₂,
    hβ₂_sign, hω₂_sign, hw₂N_lo⟩ :=
    pointwise_cone_step_estimates hperp hφ₀_norm hφ₀_rep hCT hCw hc hrho0 hsigma0 hsigma1
      hε0.le hε_half hε_bound hx₂ hexp₂
  obtain ⟨he₁N_pos, he₁_le_N, hw₁_lo, _, _, hβ₁_approx, hsum₁,
    hβ₁_sign, hω₁_sign, _⟩ :=
    pointwise_cone_step_estimates hperp hφ₀_norm hφ₀_rep hCT hCw hc hrho0 hsigma0 hsigma1
      hε0.le hε_half hε_bound hx₁ hexp₁
  have hhalf_lo : 0 < (1 / 2 : ℝ) - ε₀ := by linarith only [hε_eighth]
  have hw₂_ne : newtonStep f x₂ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hhalf_lo he₂N_pos) hw₂_lo)
  have hw₁_ne : newtonStep f x₁ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hhalf_lo he₁N_pos) hw₁_lo)
  obtain ⟨_, _, _, h1μ_pos, habs_μ, _, _⟩ :=
    safeguarded_weight_bounds hr0 hr1 hw₂_ne hw₁_ne
  set γ := na1Gamma (newtonStep f x₂) (newtonStep f x₁)
  set lam := adaptiveGammaSafeguardFactor rHat (newtonStep f x₂) (newtonStep f x₁) γ
  set μ := lam * γ
  set x₃ := adaptiveGammaSafeguardStep rHat x₂ x₁ (newtonStep f x₂) (newtonStep f x₁) γ
  have hx₃_split : x₃ - xStar =
      (1 - μ) • (newtonNext f x₂ - xStar) + μ • (newtonNext f x₁ - xStar) := by
    dsimp only [x₃]
    rw [adaptiveGammaSafeguardStep_apply, newtonNext_apply, newtonNext_apply]
    dsimp only [μ]
    module
  have hR_bound : ‖rangeProj (fderiv ℝ f xStar) (x₃ - xStar)‖ ≤
      (2 * C_R) * max (|1 - μ| * ‖x₂ - xStar‖ ^ 2) (|μ| * ‖x₁ - xStar‖ ^ 2) := by
    rw [hx₃_split, map_add, map_smul, map_smul]
    calc ‖(1 - μ) • rangeProj (fderiv ℝ f xStar) (newtonNext f x₂ - xStar) +
            μ • rangeProj (fderiv ℝ f xStar) (newtonNext f x₁ - xStar)‖
        ≤ |1 - μ| * (C_R * ‖x₂ - xStar‖ ^ 2) + |μ| * (C_R * ‖x₁ - xStar‖ ^ 2) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hexp₂.2.2.2.2.1
          · rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hexp₁.2.2.2.2.1
      _ = C_R * (|1 - μ| * ‖x₂ - xStar‖ ^ 2 + |μ| * ‖x₁ - xStar‖ ^ 2) := by ring
      _ ≤ (2 * C_R) * max (|1 - μ| * ‖x₂ - xStar‖ ^ 2) (|μ| * ‖x₁ - xStar‖ ^ 2) := by
          have hl := le_max_left (|1 - μ| * ‖x₂ - xStar‖ ^ 2) (|μ| * ‖x₁ - xStar‖ ^ 2)
          have hr := le_max_right (|1 - μ| * ‖x₂ - xStar‖ ^ 2) (|μ| * ‖x₁ - xStar‖ ^ 2)
          nlinarith only [hl, hr, hCR]
  have hratio_le : ‖newtonStep f x₂‖ / ‖newtonStep f x₁‖ ≤ ((1 / 2 + ε₀) / (1 / 2 - ε₀)) *
      (‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ /
        ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖) := by
    rw [div_mul_div_comm,
      div_le_div_iff₀ (norm_pos_iff.mpr hw₁_ne) (mul_pos hhalf_lo he₁N_pos)]
    calc ‖newtonStep f x₂‖ * ((1 / 2 - ε₀) * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖)
        ≤ ((1 / 2 + ε₀) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖) *
            ((1 / 2 - ε₀) * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖) := by gcongr
      _ ≤ ((1 / 2 + ε₀) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖) *
            ‖newtonStep f x₁‖ := by gcongr
  have hfactor_le_two : (1 / 2 + ε₀) / (1 / 2 - ε₀) ≤ 2 := by
    rw [div_le_iff₀ hhalf_lo]; linarith only [hε_eighth]
  have habs_μ_eN : |μ| * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ ≤
      2 * (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ := by
    have he₁N_ne : ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ ≠ 0 := he₁N_pos.ne'
    have h1 : (1 - μ) * rHat * (‖newtonStep f x₂‖ / ‖newtonStep f x₁‖) ≤
        (1 - μ) * 1 * (2 * (‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ /
          ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr1.le h1μ_pos.le)
        (hratio_le.trans (mul_le_mul_of_nonneg_right hfactor_le_two (by positivity)))
        (by positivity) (by positivity)
    calc |μ| * ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖
        ≤ ((1 - μ) * rHat * (‖newtonStep f x₂‖ / ‖newtonStep f x₁‖)) *
            ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ :=
          mul_le_mul_of_nonneg_right habs_μ (norm_nonneg _)
      _ ≤ ((1 - μ) * 1 * (2 * (‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ /
            ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖))) *
            ‖nullProj (fderiv ℝ f xStar) (x₁ - xStar)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 2 * (1 - μ) * ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ := by field_simp [he₁N_ne]
  obtain ⟨hα₃_sign, he₃N_lower⟩ := safeguarded_two_step_null_lower hφ₀_rep hr0 hr1 hε0
    hε_eighth hε_q hx₃_split h1μ_pos habs_μ he₁N_pos (norm_pos_iff.mpr hw₁_ne) hw₁_lo hw₂_hi
    hβ₂_approx hβ₁_approx halign hβ₂_sign hβ₁_sign
  have hω_prod : 0 < inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₂)) φ₀ *
      inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₁)) φ₀ := by
    have h1 : 0 < (-inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₂)) φ₀ *
        inner ℝ (nullProj (fderiv ℝ f xStar) (x₂ - xStar)) φ₀) *
      (-inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₁)) φ₀ *
        inner ℝ (nullProj (fderiv ℝ f xStar) (x₁ - xStar)) φ₀) := mul_pos hω₂_sign hω₁_sign
    have h2 : (-inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₂)) φ₀ *
        inner ℝ (nullProj (fderiv ℝ f xStar) (x₂ - xStar)) φ₀) *
      (-inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₁)) φ₀ *
        inner ℝ (nullProj (fderiv ℝ f xStar) (x₁ - xStar)) φ₀) =
      (inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₂)) φ₀ *
        inner ℝ (nullProj (fderiv ℝ f xStar) (newtonStep f x₁)) φ₀) *
      (inner ℝ (nullProj (fderiv ℝ f xStar) (x₂ - xStar)) φ₀ *
        inner ℝ (nullProj (fderiv ℝ f xStar) (x₁ - xStar)) φ₀) := by ring
    rw [h2] at h1
    exact pos_of_mul_pos_left h1 halign.le
  have hθ_lower : min (1 - rHat) (1 / 2) * (1 - μ) ≤
      dampedOptGain (newtonStep f x₂) (newtonStep f x₁) lam γ :=
    safeguarded_dampedOptGain_lower hφ₀_rep (norm_nullProj_le _) hε_eighth hw₂_ne hw₁_ne
      h1μ_pos habs_μ he₂N_pos.le hw₂_hi hw₂N_lo hω_prod
  have hN_contr : ‖nullProj (fderiv ℝ f xStar) (x₃ - xStar)‖ ≤
      (3 / 4 : ℝ) * dampedOptGain (newtonStep f x₂) (newtonStep f x₁) lam γ *
        ‖nullProj (fderiv ℝ f xStar) (x₂ - xStar)‖ :=
    safeguarded_two_step_null_contr hr1 hε0 hε_κ hx₃_split h1μ_pos hw₂_ne hw₂_hi hsum₂ hsum₁
      habs_μ_eN hθ_lower
  have hcone_bound : coneRatio (fderiv ℝ f xStar) (x₃ - xStar) ≤
      (16 * C_R * (1 + 8 * C_w) / (1 - (1 + rHat) / 2)) * max ‖x₂ - xStar‖ ‖x₁ - xStar‖ :=
    safeguarded_two_step_cone_ratio hr1 hCR hCw hε_eighth hx₃_split h1μ_pos habs_μ
      he₂N_pos he₁N_pos he₂_le_N he₁_le_N hw₁_ne hw₁_lo hw₂_Cw
      hexp₂.2.2.2.2.1 hexp₁.2.2.2.2.1 he₃N_lower
  exact ⟨hR_bound, hα₃_sign, hN_contr, hcone_bound⟩

end SafeguardedStepEstimates

end Papers.arxiv_2402_09295
