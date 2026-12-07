module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813v1, https://arxiv.org/abs/2402.08813v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.LQRModel
public import Papers.arxiv_2402_08813.AffineBounds
public import PaperLib.Analysis.Matrix.RealSpectralSplitting

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# LQR Policy Stability, Strictness Counterexample, Approximation Bounds, and Model Instability

This module formalizes the LQR model-approximation results of Section 4.4–4.5 and Appendix H:
linear feedback policy stability (`lqrLinearPolicy_isPolicyStable`), the strict-inequality
boundary counterexample on `ass:LQ` (`UnstrictAssmLQ`, `erratum1L`,
`not_unstrictAssmLQ_implies_assmStability`), the repaired strict assumption `AssmLQ` and `lem_LQ`,
the LQR approximation bounds `prop_LQR` and `prop_LQR_simple` together with the
certainty-equivalence corollary, a nontrivial 2D joint inhabitation witness
(`exists_assmLQ_nontrivial`), and Section 4.5 model instability (`not_isModelStable_lqrMDP`).

## Main declarations

* `Papers.arxiv_2402_08813.lqrLinearPolicy_isPolicyStable`,
  `Papers.arxiv_2402_08813.lqrBSigma`, `Papers.arxiv_2402_08813.lqrBSigmaOp`,
  `Papers.arxiv_2402_08813.lqrKappa`: linear policy stability criterion and LQR stability
  constants `b_Σ`, `b_σ`, and `κ`.
* `Papers.arxiv_2402_08813.UnstrictAssmLQ`, `Papers.arxiv_2402_08813.erratum1L`,
  `Papers.arxiv_2402_08813.isDPSolvable_erratum1`,
  `Papers.arxiv_2402_08813.unstrictAssmLQ_erratum1`,
  `Papers.arxiv_2402_08813.not_isPolicyStable_erratum1`,
  `Papers.arxiv_2402_08813.not_unstrictAssmLQ_implies_assmStability`: boundary counterexample
  showing unstrict `≤ 1 / γ` bounds in `ass:LQ` do not imply `AssmStability`.
* `Papers.arxiv_2402_08813.AssmLQ`, `Papers.arxiv_2402_08813.lem_LQ`: strict `< 1 / γ`
  repaired LQR assumption and proof that it implies `AssmStability` and `AssmN1`.
* `Papers.arxiv_2402_08813.lqrDStar`, `Papers.arxiv_2402_08813.lqrDHatPiStar`,
  `Papers.arxiv_2402_08813.lqrDSigma`, `Papers.arxiv_2402_08813.prop_LQR`,
  `Papers.arxiv_2402_08813.prop_LQR_simple`,
  `Papers.arxiv_2402_08813.lqr_certainty_equivalence`: LQR approximation bounds
  (`eq:LQ-bound`, `eq:LQ-bound-simple`) and certainty equivalence.
* `Papers.arxiv_2402_08813.exists_assmLQ_nontrivial`: joint inhabitation of `AssmLQ` on a
  nontrivial 2D mismatched pair `(L, Lhat)`.
* `Papers.arxiv_2402_08813.not_isModelStable_lqrMDP`: LQR models with positive action dimension
  fail `IsModelStable` for every weight function `wBar`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813v1`):
* `main.tex:881-923` (`ass:LQ`, `lem:LQ`): `lqrLinearPolicy_isPolicyStable`, `lqrBSigma`,
  `lqrBSigmaOp`, `lqrKappa`, `UnstrictAssmLQ`, `AssmLQ`, `lem_LQ`.
* `main.tex:926-984`, `1742-1844` (`prop:LQR`, `append:lqr`, certainty equivalence remark):
  `lqrDStar`, `lqrDHatPiStar`, `lqrDSigma`, `prop_LQR`, `prop_LQR_simple`,
  `lqr_certainty_equivalence`.
* `main.tex:990-991` (Section 4.5): `not_isModelStable_lqrMDP`.

## Formalization notes

* Stability threshold strictness (`main.tex:888, 897, 902-923`): `ass:LQ` in the preprint writes
  `b_Σ ≤ 1 / γ` and `b_σ ≤ 1 / γ`, whereas `IsPolicyStable` requires `γ * κ < 1`. At the boundary
  `b_Σ = 1 / γ` (witnessed by `erratum1L`), `UnstrictAssmLQ` and `AssmDPSolvable` hold while no
  Markov policy is `(κ, w)`-stable; `AssmLQ` repairs `ass:LQ` with strict `< 1 / γ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2402_08813

/-! ### 1. Linear Policy Stability and `AssmLQ` (`lem:LQ`) -/

section LinearStability

private lemma lqrWeight_eq_quad {ns : ℕ} (ℓ : ℝ) (s : Fin ns → ℝ) :
    lqrWeight ℓ s = s ⬝ᵥ ((ℓ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) *ᵥ s) + 1 := by
  rw [lqrWeight_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma trace_lqrNoiseCov_smul_one {ns na : ℕ} (L : LQRModel ns na) (ℓ : ℝ) :
    (lqrNoiseCov L * (ℓ • (1 : Matrix (Fin ns) (Fin ns) ℝ))).trace =
      ℓ * (lqrNoiseCov L).trace := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

/-- A linear feedback policy `lqrLinearPolicy K` is `(κ, lqrWeight ℓ)`-stable for `lqrMDP L`
whenever `0 < ℓ`, `0 < κ`, `L.γ * κ < 1`, `1 + ℓ * Tr(Σ_W) ≤ κ`, and
`Matrix.spectralNorm (L.A - L.B * K) ^ 2 ≤ κ`. -/
theorem lqrLinearPolicy_isPolicyStable {ns na : ℕ} (L : LQRModel ns na)
    (K : Matrix (Fin na) (Fin ns) ℝ) {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ)
    (hγκ : L.γ * κ < 1) (hSigma : 1 + ℓ * (lqrNoiseCov L).trace ≤ κ)
    (hOp : Matrix.spectralNorm (L.A - L.B * K) ^ 2 ≤ κ) :
    IsPolicyStable (lqrMDP L) κ (lqrWeight ℓ) (lqrLinearPolicy K) := by
  have hw_fun : lqrWeight (ns := ns) ℓ =
      fun s' ↦ s' ⬝ᵥ ((ℓ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) *ᵥ s') + 1 :=
    funext (lqrWeight_eq_quad ℓ)
  refine ⟨hκ, by simpa only [lqrMDP_γ] using hγκ, fun s ↦ ?_, ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [lqrLinearPolicy_apply]
    exact integrable_dirac (by simp)
  · refine ⟨Matrix.spectralNorm (L.Q + Kᵀ * L.R * K) / ℓ,
      div_nonneg (Matrix.spectralNorm_nonneg _) hℓ.le, fun s ↦ ?_⟩
    rw [policyCost_lqrLinearPolicy]
    have hbd := abs_dotProduct_mulVec_add_le_lqrWeight (L.Q + Kᵀ * L.R * K) 0 ℓ hℓ s
    rw [add_zero, abs_zero, max_eq_left (div_nonneg (Matrix.spectralNorm_nonneg _) hℓ.le)] at hbd
    exact hbd
  · rw [hw_fun]
    exact integrable_quad_policyNextKernel_lqrLinearPolicy L K (ℓ • 1) 1 s
  · have hAK : L.A *ᵥ s + L.B *ᵥ (-(K *ᵥ s)) = (L.A - L.B * K) *ᵥ s := by
      rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
    have hdot_nn : 0 ≤ s ⬝ᵥ s := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg s
    have hle1 : ((L.A - L.B * K) *ᵥ s) ⬝ᵥ ((L.A - L.B * K) *ᵥ s) ≤ κ * (s ⬝ᵥ s) :=
      (mulVec_dotProduct_mulVec_le_spectralNorm_sq (L.A - L.B * K) s).trans
        (mul_le_mul_of_nonneg_right hOp hdot_nn)
    have hle2 : ℓ * (((L.A - L.B * K) *ᵥ s) ⬝ᵥ ((L.A - L.B * K) *ᵥ s)) ≤ ℓ * (κ * (s ⬝ᵥ s)) :=
      mul_le_mul_of_nonneg_left hle1 hℓ.le
    rw [hw_fun, lqrLinearPolicy_def, policyNextKernel_detPolicy, integral_quad_lqrKernel, hAK,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      trace_lqrNoiseCov_smul_one, ← hw_fun, lqrWeight_apply]
    linarith

/-- Corollary of `lqrLinearPolicy_isPolicyStable` phrased with `Matrix.singularValue ... 0 ^ 2`.
-/
theorem lqrLinearPolicy_isPolicyStable_of_singularValue {ns na : ℕ} (L : LQRModel ns na)
    (K : Matrix (Fin na) (Fin ns) ℝ) {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ)
    (hγκ : L.γ * κ < 1) (hSigma : 1 + ℓ * (lqrNoiseCov L).trace ≤ κ)
    (hOp : (L.A - L.B * K).singularValue 0 ^ 2 ≤ κ) :
    IsPolicyStable (lqrMDP L) κ (lqrWeight ℓ) (lqrLinearPolicy K) :=
  lqrLinearPolicy_isPolicyStable L K hℓ hκ hγκ hSigma
    (by rwa [← Matrix.singularValue_zero_eq_spectralNorm])

/-- Disturbance trace bound `b_Σ = max (1 + ℓ Tr(Σ_W)) (1 + ℓ Tr(\hat Σ_W))` (`main.tex:885`).
-/
def lqrBSigma {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ) : ℝ :=
  max (1 + ℓ * (lqrNoiseCov L).trace) (1 + ℓ * (lqrNoiseCov Lhat).trace)

/-- Definitional expansion of `lqrBSigma`. -/
theorem lqrBSigma_def {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ) :
    lqrBSigma L Lhat ℓ =
      max (1 + ℓ * (lqrNoiseCov L).trace) (1 + ℓ * (lqrNoiseCov Lhat).trace) :=
  (rfl)

/-- `1 ≤ lqrBSigma L Lhat ℓ` whenever `0 ≤ ℓ`. -/
theorem one_le_lqrBSigma {ns na : ℕ} (L Lhat : LQRModel ns na) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    1 ≤ lqrBSigma L Lhat ℓ := by
  rw [lqrBSigma_def]
  exact le_max_of_le_left
    (le_add_of_nonneg_right (mul_nonneg hℓ (trace_lqrNoiseCov_nonneg L)))

/-- Closed-loop operator-norm bound `b_σ` (`main.tex:892-897`). -/
def lqrBSigmaOp {ns na : ℕ} (L Lhat : LQRModel ns na)
    (Kstar Khatstar Kmustar : Matrix (Fin na) (Fin ns) ℝ) : ℝ :=
  max
    (max ((L.A - L.B * Kstar).singularValue 0 ^ 2)
      ((L.A - L.B * Khatstar).singularValue 0 ^ 2))
    (max ((Lhat.A - Lhat.B * Khatstar).singularValue 0 ^ 2)
      ((L.A - L.B * Kmustar).singularValue 0 ^ 2))

/-- Definitional expansion of `lqrBSigmaOp`. -/
theorem lqrBSigmaOp_def {ns na : ℕ} (L Lhat : LQRModel ns na)
    (Kstar Khatstar Kmustar : Matrix (Fin na) (Fin ns) ℝ) :
    lqrBSigmaOp L Lhat Kstar Khatstar Kmustar =
      max
        (max ((L.A - L.B * Kstar).singularValue 0 ^ 2)
          ((L.A - L.B * Khatstar).singularValue 0 ^ 2))
        (max ((Lhat.A - Lhat.B * Khatstar).singularValue 0 ^ 2)
          ((L.A - L.B * Kmustar).singularValue 0 ^ 2)) :=
  (rfl)

/-- Nonnegativity of `lqrBSigmaOp`. -/
theorem lqrBSigmaOp_nonneg {ns na : ℕ} (L Lhat : LQRModel ns na)
    (Kstar Khatstar Kmustar : Matrix (Fin na) (Fin ns) ℝ) :
    0 ≤ lqrBSigmaOp L Lhat Kstar Khatstar Kmustar := by
  rw [lqrBSigmaOp_def]
  exact le_max_of_le_left (le_max_of_le_left (sq_nonneg _))

/-- Combined LQR stability constant `κ = max b_Σ b_σ` (`main.tex:922`). -/
def lqrKappa {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ)
    (P Phat : Matrix (Fin ns) (Fin ns) ℝ) : ℝ :=
  max (lqrBSigma L Lhat ℓ)
    (lqrBSigmaOp L Lhat (lqrGainMat L P) (lqrGainMat Lhat Phat) (lqrGainMat L Phat))

/-- Definitional expansion of `lqrKappa`. -/
theorem lqrKappa_def {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ)
    (P Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    lqrKappa L Lhat ℓ P Phat =
      max (lqrBSigma L Lhat ℓ)
        (lqrBSigmaOp L Lhat (lqrGainMat L P) (lqrGainMat Lhat Phat) (lqrGainMat L Phat)) :=
  (rfl)

/-- `1 ≤ lqrKappa L Lhat ℓ P Phat` whenever `0 ≤ ℓ`. -/
theorem one_le_lqrKappa {ns na : ℕ} (L Lhat : LQRModel ns na) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (P Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    1 ≤ lqrKappa L Lhat ℓ P Phat := by
  rw [lqrKappa_def]
  exact (one_le_lqrBSigma L Lhat hℓ).trans (le_max_left _ _)

/-- `0 < lqrKappa L Lhat ℓ P Phat` whenever `0 ≤ ℓ`. -/
theorem lqrKappa_pos {ns na : ℕ} (L Lhat : LQRModel ns na) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (P Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    0 < lqrKappa L Lhat ℓ P Phat :=
  zero_lt_one.trans_le (one_le_lqrKappa L Lhat hℓ P Phat)

private lemma coe_lqrQuadFun {ns : ℕ} (P : Matrix (Fin ns) (Fin ns) ℝ) (q ℓ : ℝ) (hℓ : 0 < ℓ)
    (hP : P.IsSymm) :
    (lqrQuadFun P q ℓ hℓ hP : (Fin ns → ℝ) → ℝ) = fun s ↦ s ⬝ᵥ (P *ᵥ s) + q :=
  funext (lqrQuadFun_apply P q ℓ hℓ hP)

/-- Unstrict version of Assumption `ass:LQ` (`main.tex:882-900`) using `≤ 1 / γ`, refuted at the
boundary `b_Σ = 1 / γ` by `not_unstrictAssmLQ_implies_assmStability`. -/
structure UnstrictAssmLQ {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ))
    (P Phat : Matrix (Fin ns) (Fin ns) ℝ) : Prop where
  /-- `P` is a stabilizing DARE solution for `L`. -/
  p_dare : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P
  /-- `Phat` is a stabilizing DARE solution for `Lhat`. -/
  phat_dare : Matrix.IsStabilizingDARE (√Lhat.γ • Lhat.A) (√Lhat.γ • Lhat.B) Lhat.Q Lhat.R Phat
  /-- `hDP.origOptVal` equals the DARE quadratic value function of `(L, P)`. -/
  orig_opt_val_eq : hDP.origOptVal =
    lqrQuadFun P (L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)) ℓ hℓ
      (Matrix.isStabilizingDARE_iff.mp p_dare).1.isHermitian.isSymm
  /-- `hDP.hatOptVal` equals the DARE quadratic value function of `(Lhat, Phat)`. -/
  hat_opt_val_eq : hDP.hatOptVal =
    lqrQuadFun Phat (Lhat.γ * (lqrNoiseCov Lhat * Phat).trace / (1 - Lhat.γ)) ℓ hℓ
      (Matrix.isStabilizingDARE_iff.mp phat_dare).1.isHermitian.isSymm
  /-- Unstrict disturbance trace bound `b_Σ ≤ 1 / γ`. -/
  b_sigma_le : lqrBSigma L Lhat ℓ ≤ 1 / L.γ
  /-- Unstrict closed-loop operator-norm bound `b_σ ≤ 1 / γ`. -/
  b_sigma_op_le :
    lqrBSigmaOp L Lhat (lqrGainMat L P) (lqrGainMat Lhat Phat) (lqrGainMat L Phat) ≤ 1 / L.γ

/-- Under `UnstrictAssmLQ`, `lqrLinearPolicy (lqrGainMat L P)` is greedy for `hDP.origOptVal`. -/
theorem UnstrictAssmLQ.piStar_mem_greedySet {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : UnstrictAssmLQ L Lhat ℓ hℓ hDP P Phat) :
    lqrLinearPolicy (lqrGainMat L P) ∈ greedySet (lqrMDP L) hDP.origOptVal := by
  rw [hLQ.orig_opt_val_eq, coe_lqrQuadFun]
  exact greedySet_lqrQuadFun L (Matrix.isStabilizingDARE_iff.mp hLQ.p_dare).1 _

/-- Under `UnstrictAssmLQ`, `lqrLinearPolicy (lqrGainMat Lhat Phat)` is greedy for
`hDP.hatOptVal` in `lqrMDP Lhat`. -/
theorem UnstrictAssmLQ.piHatStar_mem_greedySet {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : UnstrictAssmLQ L Lhat ℓ hℓ hDP P Phat) :
    lqrLinearPolicy (lqrGainMat Lhat Phat) ∈ greedySet (lqrMDP Lhat) hDP.hatOptVal := by
  rw [hLQ.hat_opt_val_eq, coe_lqrQuadFun]
  exact greedySet_lqrQuadFun Lhat (Matrix.isStabilizingDARE_iff.mp hLQ.phat_dare).1 _

/-- Under `UnstrictAssmLQ`, `lqrLinearPolicy (lqrGainMat L Phat)` is greedy for `hDP.hatOptVal`
in `lqrMDP L`. -/
theorem UnstrictAssmLQ.muStar_mem_greedySet {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : UnstrictAssmLQ L Lhat ℓ hℓ hDP P Phat) :
    lqrLinearPolicy (lqrGainMat L Phat) ∈ greedySet (lqrMDP L) hDP.hatOptVal := by
  rw [hLQ.hat_opt_val_eq, coe_lqrQuadFun]
  exact greedySet_lqrQuadFun L (Matrix.isStabilizingDARE_iff.mp hLQ.phat_dare).1 _

/-- Repaired strict Assumption `ass:LQ` (`main.tex:882-900`), replacing `≤ 1 / γ` with strict
inequalities `b_Σ < 1 / γ` and `b_σ < 1 / γ` so that `γ * κ < 1` holds for `κ = max b_Σ b_σ`.
-/
structure AssmLQ {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ))
    (P Phat : Matrix (Fin ns) (Fin ns) ℝ) : Prop where
  /-- `P` is a stabilizing DARE solution for `L`. -/
  p_dare : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P
  /-- `Phat` is a stabilizing DARE solution for `Lhat`. -/
  phat_dare : Matrix.IsStabilizingDARE (√Lhat.γ • Lhat.A) (√Lhat.γ • Lhat.B) Lhat.Q Lhat.R Phat
  /-- `hDP.origOptVal` equals the DARE quadratic value function of `(L, P)`. -/
  orig_opt_val_eq : hDP.origOptVal =
    lqrQuadFun P (L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)) ℓ hℓ
      (Matrix.isStabilizingDARE_iff.mp p_dare).1.isHermitian.isSymm
  /-- `hDP.hatOptVal` equals the DARE quadratic value function of `(Lhat, Phat)`. -/
  hat_opt_val_eq : hDP.hatOptVal =
    lqrQuadFun Phat (Lhat.γ * (lqrNoiseCov Lhat * Phat).trace / (1 - Lhat.γ)) ℓ hℓ
      (Matrix.isStabilizingDARE_iff.mp phat_dare).1.isHermitian.isSymm
  /-- Strict disturbance trace bound `b_Σ < 1 / γ`. -/
  b_sigma_lt : lqrBSigma L Lhat ℓ < 1 / L.γ
  /-- Strict closed-loop operator-norm bound `b_σ < 1 / γ`. -/
  b_sigma_op_lt :
    lqrBSigmaOp L Lhat (lqrGainMat L P) (lqrGainMat Lhat Phat) (lqrGainMat L Phat) < 1 / L.γ

/-- Weakening from strict `AssmLQ` to unstrict `UnstrictAssmLQ`. -/
theorem AssmLQ.toUnstrictAssmLQ {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    UnstrictAssmLQ L Lhat ℓ hℓ hDP P Phat :=
  ⟨hLQ.p_dare, hLQ.phat_dare, hLQ.orig_opt_val_eq, hLQ.hat_opt_val_eq,
    hLQ.b_sigma_lt.le, hLQ.b_sigma_op_lt.le⟩

/-- Under `AssmLQ`, `0 < lqrKappa L Lhat ℓ P Phat`. -/
theorem AssmLQ.κ_pos {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (_hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    0 < lqrKappa L Lhat ℓ P Phat :=
  lqrKappa_pos L Lhat hℓ.le P Phat

/-- Under `AssmLQ`, `L.γ * lqrKappa L Lhat ℓ P Phat < 1`. -/
theorem AssmLQ.γ_mul_κ_lt_one {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    L.γ * lqrKappa L Lhat ℓ P Phat < 1 := by
  have hlt : lqrKappa L Lhat ℓ P Phat < 1 / L.γ := by
    rw [lqrKappa_def]
    exact max_lt hLQ.b_sigma_lt hLQ.b_sigma_op_lt
  simpa only [mul_one_div, mul_div_cancel₀ _ L.γ_pos.ne'] using
    mul_lt_mul_of_pos_left hlt L.γ_pos

/-- Under `AssmLQ`, `lqrLinearPolicy (lqrGainMat L P)` is greedy for `hDP.origOptVal`. -/
theorem AssmLQ.piStar_mem_greedySet {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    lqrLinearPolicy (lqrGainMat L P) ∈ greedySet (lqrMDP L) hDP.origOptVal :=
  hLQ.toUnstrictAssmLQ.piStar_mem_greedySet

/-- Under `AssmLQ`, `lqrLinearPolicy (lqrGainMat Lhat Phat)` is greedy for `hDP.hatOptVal` in
`lqrMDP Lhat`. -/
theorem AssmLQ.piHatStar_mem_greedySet {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    lqrLinearPolicy (lqrGainMat Lhat Phat) ∈ greedySet (lqrMDP Lhat) hDP.hatOptVal :=
  hLQ.toUnstrictAssmLQ.piHatStar_mem_greedySet

/-- Under `AssmLQ`, `lqrLinearPolicy (lqrGainMat L Phat)` is greedy for `hDP.hatOptVal` in
`lqrMDP L`. -/
theorem AssmLQ.muStar_mem_greedySet {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    lqrLinearPolicy (lqrGainMat L Phat) ∈ greedySet (lqrMDP L) hDP.hatOptVal :=
  hLQ.toUnstrictAssmLQ.muStar_mem_greedySet

/-- Under `AssmLQ`, `lqrLinearPolicy (lqrGainMat L P)` is `(lqrKappa, lqrWeight ℓ)`-stable for
`lqrMDP L`. -/
theorem AssmLQ.piStar_isPolicyStable {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    IsPolicyStable (lqrMDP L) (lqrKappa L Lhat ℓ P Phat) (lqrWeight ℓ)
      (lqrLinearPolicy (lqrGainMat L P)) :=
  lqrLinearPolicy_isPolicyStable_of_singularValue L (lqrGainMat L P) hℓ hLQ.κ_pos
    hLQ.γ_mul_κ_lt_one ((le_max_left _ _).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))

/-- Under `AssmLQ`, `lqrLinearPolicy (lqrGainMat Lhat Phat)` is `(lqrKappa, lqrWeight ℓ)`-stable
for `lqrMDP L`. -/
theorem AssmLQ.piHatStar_isPolicyStable_orig {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    IsPolicyStable (lqrMDP L) (lqrKappa L Lhat ℓ P Phat) (lqrWeight ℓ)
      (lqrLinearPolicy (lqrGainMat Lhat Phat)) :=
  lqrLinearPolicy_isPolicyStable_of_singularValue L (lqrGainMat Lhat Phat) hℓ hLQ.κ_pos
    hLQ.γ_mul_κ_lt_one ((le_max_left _ _).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))

/-- Under `AssmLQ`, `lqrLinearPolicy (lqrGainMat Lhat Phat)` is `(lqrKappa, lqrWeight ℓ)`-stable
for `lqrMDP Lhat`. -/
theorem AssmLQ.piHatStar_isPolicyStable_hat {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    IsPolicyStable (lqrMDP Lhat) (lqrKappa L Lhat ℓ P Phat) (lqrWeight ℓ)
      (lqrLinearPolicy (lqrGainMat Lhat Phat)) := by
  have hγ_eq : Lhat.γ = L.γ := by simpa only [lqrMDP_γ] using hDP.γ_eq
  exact lqrLinearPolicy_isPolicyStable_of_singularValue Lhat (lqrGainMat Lhat Phat) hℓ hLQ.κ_pos
    (by simpa only [hγ_eq] using hLQ.γ_mul_κ_lt_one)
    ((le_max_right _ _).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- Under `AssmLQ`, `lqrLinearPolicy (lqrGainMat L Phat)` is `(lqrKappa, lqrWeight ℓ)`-stable
for `lqrMDP L`. -/
theorem AssmLQ.muStar_isPolicyStable {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    IsPolicyStable (lqrMDP L) (lqrKappa L Lhat ℓ P Phat) (lqrWeight ℓ)
      (lqrLinearPolicy (lqrGainMat L Phat)) :=
  lqrLinearPolicy_isPolicyStable_of_singularValue L (lqrGainMat L Phat) hℓ hLQ.κ_pos
    hLQ.γ_mul_κ_lt_one ((le_max_left _ _).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- `Lemma 7` (`main.tex:902-923`, repaired): strict `AssmLQ` implies both
`AssmStability` and `AssmN1` with constant `κ = lqrKappa L Lhat ℓ P Phat`. -/
theorem lem_LQ {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    AssmStability (lqrMDP L) (lqrMDP Lhat) (lqrKappa L Lhat ℓ P Phat) (lqrWeight ℓ) hDP ∧
      AssmN1 (lqrMDP L) (lqrMDP Lhat) (lqrKappa L Lhat ℓ P Phat) (lqrWeight ℓ) hDP := by
  refine ⟨⟨⟨lqrLinearPolicy (lqrGainMat L P), hLQ.piStar_mem_greedySet,
      mem_policyStableSet_iff.mpr
        ⟨instIsMarkovKernelLqrLinearPolicy _, hLQ.piStar_isPolicyStable⟩⟩,
    ⟨lqrLinearPolicy (lqrGainMat Lhat Phat),
      ⟨hLQ.piHatStar_mem_greedySet,
        mem_policyStableSet_iff.mpr
          ⟨instIsMarkovKernelLqrLinearPolicy _, hLQ.piHatStar_isPolicyStable_orig⟩⟩,
      mem_policyStableSet_iff.mpr
        ⟨instIsMarkovKernelLqrLinearPolicy _, hLQ.piHatStar_isPolicyStable_hat⟩⟩⟩, ?_⟩
  rw [assmN1_iff]
  exact ⟨lqrLinearPolicy (lqrGainMat L Phat), hLQ.muStar_mem_greedySet,
    mem_policyStableSet_iff.mpr
      ⟨instIsMarkovKernelLqrLinearPolicy _, hLQ.muStar_isPolicyStable⟩⟩

end LinearStability

/-! ### 2. Symmetric Rademacher Noise Helper and Strictness Counterexample -/

section NoiseAndErratum1

private def symmDiracNoise {n : ℕ} (v : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac v + (1 / 2 : ℝ≥0∞) • Measure.dirac (-v)

private lemma isProbabilityMeasure_symmDiracNoise {n : ℕ} (v : Fin n → ℝ) :
    IsProbabilityMeasure (symmDiracNoise v) := by
  refine ⟨?_⟩
  simp only [symmDiracNoise, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma memLp_symmDiracNoise {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    MemLp (fun w : Fin n → ℝ ↦ w i) 2 (symmDiracNoise v) := by
  have hc : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  exact ((memLp_dirac eNorm_lt_top).smul_measure hc).add_measure
    ((memLp_dirac eNorm_lt_top).smul_measure hc)

private lemma integral_symmDiracNoise {n : ℕ} (v : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : StronglyMeasurable f) :
    ∫ w, f w ∂(symmDiracNoise v) = (1 / 2 : ℝ) * f v + (1 / 2 : ℝ) * f (-v) := by
  have hc : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have h1 := (integrable_dirac' (a := v) hf eNorm_lt_top).smul_measure hc
  have h2 := (integrable_dirac' (a := -v) hf eNorm_lt_top).smul_measure hc
  rw [symmDiracNoise, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ v hf, integral_dirac' _ (-v) hf]
  simp only [smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma lintegral_symmDiracNoise {n : ℕ} (v : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ w, g w ∂(symmDiracNoise v) = (1 / 2 : ℝ≥0∞) * g v + (1 / 2 : ℝ≥0∞) * g (-v) := by
  rw [symmDiracNoise, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hg, lintegral_dirac' _ hg]
  rfl

private lemma vecMean_symmDiracNoise {n : ℕ} (v : Fin n → ℝ) :
    vecMean (symmDiracNoise v) id = 0 := by
  ext i
  have hf : StronglyMeasurable (fun w : Fin n → ℝ ↦ w i) :=
    (continuous_apply i).measurable.stronglyMeasurable
  change ∫ w : Fin n → ℝ, w i ∂(symmDiracNoise v) = 0
  rw [integral_symmDiracNoise v hf, Pi.neg_apply]
  ring

private lemma vecSecondMoment_symmDiracNoise {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    vecSecondMoment (symmDiracNoise v) id i j = v i * v j := by
  have hf : StronglyMeasurable (fun w : Fin n → ℝ ↦ w i * w j) :=
    ((continuous_apply i).mul (continuous_apply j)).measurable.stronglyMeasurable
  change ∫ w : Fin n → ℝ, w i * w j ∂(symmDiracNoise v) = v i * v j
  simp only [integral_symmDiracNoise v hf, Pi.neg_apply]
  ring

private lemma integral_dirac_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : StronglyMeasurable f)
    (h0 : f 0 = 0) : ∫ w : Fin n → ℝ, f w ∂(Measure.dirac 0) = 0 := by
  rw [integral_dirac' f 0 hf, h0]

/-- Symmetric Rademacher disturbance `0.5 δ_1 + 0.5 δ_{-1}` on `ℝ¹` for the Erratum 1
counterexample (`b_Σ = 1 / γ = 2`). -/
def erratum1Noise : Measure (Fin 1 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ -1)

/-- Definitional expansion of `erratum1Noise`. -/
theorem erratum1Noise_def :
    erratum1Noise =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ -1) :=
  (rfl)

/-- 1D LQR counterexample `erratum1L` (`A = 0, B = 1, Q = 1, R = 1, γ = 1 / 2, Σ_W = 1`, `ℓ = 1`)
satisfying `AssmDPSolvable` and `UnstrictAssmLQ` at the boundary `b_Σ = 2 = 1 / γ` while having
zero `(κ, lqrWeight 1)`-stable policies. -/
def erratum1L : LQRModel 1 1 where
  A := 0
  B := 1
  Q := 1
  hQ_psd := Matrix.PosDef.one.posSemidef
  R := 1
  hR_pd := Matrix.PosDef.one
  noise := erratum1Noise
  isProbabilityMeasure_noise := isProbabilityMeasure_symmDiracNoise _
  memLp_noise := memLp_symmDiracNoise _
  vecMean_noise := vecMean_symmDiracNoise _
  γ := 1 / 2
  γ_pos := by norm_num
  γ_lt_one := by norm_num

private lemma erratum1L_A : erratum1L.A = 0 := rfl
private lemma erratum1L_B : erratum1L.B = 1 := rfl
private lemma erratum1L_Q : erratum1L.Q = 1 := rfl
private lemma erratum1L_R : erratum1L.R = 1 := rfl
private lemma erratum1L_γ : erratum1L.γ = 1 / 2 := rfl

/-- `lqrNoiseCov erratum1L = 1` and its trace is `1`. -/
theorem lqrNoiseCov_erratum1 : lqrNoiseCov erratum1L = 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  rw [lqrNoiseCov_eq_vecSecondMoment]
  change vecSecondMoment (symmDiracNoise (fun _ : Fin 1 ↦ 1)) id 0 0 =
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  rw [vecSecondMoment_symmDiracNoise]
  simp

private lemma erratum1_q_eq :
    erratum1L.γ * (lqrNoiseCov erratum1L * 1).trace / (1 - erratum1L.γ) = 1 := by
  rw [lqrNoiseCov_erratum1, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, erratum1L_γ]
  norm_num

/-- `P = 1` is a stabilizing DARE solution for `erratum1L`. -/
theorem isStabilizingDARE_erratum1 :
    Matrix.IsStabilizingDARE (√erratum1L.γ • erratum1L.A) (√erratum1L.γ • erratum1L.B)
      erratum1L.Q erratum1L.R 1 := by
  rw [Matrix.isStabilizingDARE_iff]
  have hricc : Matrix.riccatiStep (√erratum1L.γ • erratum1L.A)
      (√erratum1L.γ • erratum1L.B) erratum1L.Q erratum1L.R 1 = 1 := by
    simp [Matrix.riccatiStep_def, erratum1L_A, erratum1L_Q]
  have hgain : Matrix.lqrGain (√erratum1L.γ • erratum1L.A)
      (√erratum1L.γ • erratum1L.B) erratum1L.R 1 = 0 := by
    rw [Matrix.lqrGain_def, erratum1L_A, smul_zero, Matrix.mul_zero, Matrix.mul_zero]
  refine ⟨Matrix.PosDef.one.posSemidef, hricc, ?_⟩
  rw [hgain, erratum1L_A, smul_zero, Matrix.mul_zero, sub_zero]
  exact Matrix.isSchurStable_zero

private lemma integrable_of_valueSet {ns na : ℕ} (L : LQRModel ns na) {ℓ : ℝ}
    {v : WeightedSupFun (Fin ns → ℝ) (lqrWeight ℓ)}
    (hv : v ∈ valueSet (lqrMDP L) (lqrWeight ℓ)) (s : Fin ns → ℝ) (a : Fin na → ℝ) :
    Integrable v ((lqrMDP L).kernel (s, a)) := by
  obtain ⟨hv_m, -⟩ := mem_valueSet_iff.mp hv
  obtain ⟨C, _, hC⟩ := v.bdd
  have hw_fun : lqrWeight (ns := ns) ℓ =
      fun s' ↦ s' ⬝ᵥ ((ℓ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) *ᵥ s') + 1 :=
    funext (lqrWeight_eq_quad ℓ)
  have hint_w : Integrable (lqrWeight ℓ) ((lqrMDP L).kernel (s, a)) := by
    rw [hw_fun]
    exact integrable_quad_lqrKernel L (ℓ • 1) 1 s a
  exact (hint_w.const_mul C).mono' hv_m.aestronglyMeasurable (ae_of_all _ hC)

/-- `lqrMDP erratum1L` is DP-solvable with respect to `lqrWeight 1`. -/
theorem isDPSolvable_erratum1 : IsDPSolvable (lqrMDP erratum1L) (lqrWeight 1) := by
  have hkern_indep : ∀ s a : Fin 1 → ℝ,
      (lqrMDP erratum1L).kernel (s, a) = (lqrMDP erratum1L).kernel (0, a) := fun s a ↦ by
    simp only [lqrMDP_kernel_apply, erratum1L_A, Matrix.zero_mulVec, zero_add]
  have hopt_form : ∀ v ∈ valueSet (lqrMDP erratum1L) (lqrWeight 1), ∃ c : ℝ, 0 ≤ c ∧
      ∀ s : Fin 1 → ℝ,
        bellmanOptOpEReal (lqrMDP erratum1L) v s = ((s ⬝ᵥ s + c : ℝ) : EReal) := by
    intro v hv
    have hv_lb : ∀ s', 0 ≤ v s' := fun s' ↦ by
      simpa only [lqrMDP_cMinDiv] using (mem_valueSet_iff.mp hv).2 s'
    let g : (Fin 1 → ℝ) → ℝ := fun a ↦
      a ⬝ᵥ a + (1 / 2 : ℝ) * ∫ s', v s' ∂((lqrMDP erratum1L).kernel (0, a))
    have hg_nn : ∀ a, 0 ≤ g a := fun a ↦ by
      have haa : 0 ≤ a ⬝ᵥ a := by
        simpa only [star_trivial] using dotProduct_self_star_nonneg a
      have hint : 0 ≤ ∫ s', v s' ∂((lqrMDP erratum1L).kernel (0, a)) :=
        integral_nonneg hv_lb
      dsimp only [g]; positivity
    let c : ℝ := sInf (Set.range g)
    have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨a, rfl⟩; exact hg_nn a⟩
    have hc_nn : 0 ≤ c := le_csInf (Set.range_nonempty g) (by rintro _ ⟨a, rfl⟩; exact hg_nn a)
    refine ⟨c, hc_nn, fun s ↦ ?_⟩
    have hact : ∀ a, bellmanActionEReal (lqrMDP erratum1L) v s a =
        ((s ⬝ᵥ s + g a : ℝ) : EReal) := fun a ↦ by
      have hint_v := integrable_of_valueSet erratum1L hv s a
      rw [bellmanActionEReal_def, lqrMDP_cost, erratum1L_Q, erratum1L_R, Matrix.one_mulVec,
        Matrix.one_mulVec, lqrMDP_γ, erratum1L_γ, extIntegral_eq_coe_integral hint_v,
        hkern_indep s a, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      dsimp only [g]
      ring
    rw [bellmanOptOpEReal_def]
    simp_rw [hact]
    have hge_bot : ((s ⬝ᵥ s + c : ℝ) : EReal) ≤
        ⨅ a : Fin 1 → ℝ, ((s ⬝ᵥ s + g a : ℝ) : EReal) :=
      le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr (add_le_add le_rfl (csInf_le hbdd ⟨a, rfl⟩))
    refine le_antisymm ?_ hge_bot
    have hlt_top : (⨅ a : Fin 1 → ℝ, ((s ⬝ᵥ s + g a : ℝ) : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ 0)
    have hne_bot : (⨅ a : Fin 1 → ℝ, ((s ⬝ᵥ s + g a : ℝ) : EReal)) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hge_bot)
    rw [← EReal.coe_toReal hlt_top hne_bot, EReal.coe_le_coe_iff]
    have hle_a : ∀ a, (⨅ b : Fin 1 → ℝ, ((s ⬝ᵥ s + g b : ℝ) : EReal)).toReal - s ⬝ᵥ s ≤ g a :=
      fun a ↦ by
        have h1 : (⨅ b : Fin 1 → ℝ, ((s ⬝ᵥ s + g b : ℝ) : EReal)) ≤
            ((s ⬝ᵥ s + g a : ℝ) : EReal) := iInf_le _ a
        rw [← EReal.coe_toReal hlt_top hne_bot, EReal.coe_le_coe_iff] at h1
        linarith
    linarith [le_csInf (Set.range_nonempty g) (by rintro _ ⟨a, rfl⟩; exact hle_a a)]
  refine ⟨fun v hv s ↦ by rw [(hopt_form v hv).choose_spec.2 s]; exact EReal.coe_ne_top _,
    fun v hv ↦ ?_, ?_⟩
  · obtain ⟨c, hc_nn, hc⟩ := hopt_form v hv
    refine ⟨lqrQuadFun 1 c 1 one_pos Matrix.isSymm_one,
      lqrQuadFun_mem_valueSet erratum1L Matrix.PosDef.one.posSemidef hc_nn one_pos, fun s ↦ ?_⟩
    rw [lqrQuadFun_apply, Matrix.one_mulVec, bellmanOptOpReal_def, hc s, EReal.toReal_coe]
  · refine ⟨lqrQuadFun 1 1 1 one_pos Matrix.isSymm_one,
      lqrQuadFun_mem_valueSet erratum1L Matrix.PosDef.one.posSemidef zero_le_one one_pos,
      ?_, ?_, ?_⟩
    · have hdet : Matrix.IsDetectable (√erratum1L.γ • erratum1L.A)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [erratum1L_A, smul_zero]
        exact Matrix.isSchurStable_zero.isDetectable 1
      intro π _ s
      have hle := le_valueFn_of_isStabilizingDARE_of_isDetectable erratum1L
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (by rw [erratum1L_Q, Matrix.transpose_one, Matrix.mul_one])
        hdet isStabilizingDARE_erratum1 π s
      rw [erratum1_q_eq, Matrix.one_mulVec] at hle
      simpa only [lqrQuadFun_apply, Matrix.one_mulVec] using hle
    · refine ⟨lqrLinearPolicy (lqrGainMat erratum1L 1), instIsMarkovKernelLqrLinearPolicy _,
        fun s ↦ ?_⟩
      have hval := valueFn_lqrGain_of_isStabilizingDARE erratum1L isStabilizingDARE_erratum1 s
      rw [erratum1_q_eq, Matrix.one_mulVec] at hval
      simpa only [lqrQuadFun_apply, Matrix.one_mulVec] using hval
    · intro s
      have hbell := bellmanOptOpEReal_lqrQuadFun erratum1L Matrix.PosDef.one.posSemidef 1 s
      have hdare := (Matrix.isStabilizingDARE_iff.mp isStabilizingDARE_erratum1).2.1
      have hq : erratum1L.γ * (1 + (lqrNoiseCov erratum1L * 1).trace) = 1 := by
        rw [lqrNoiseCov_erratum1, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, erratum1L_γ]
        norm_num
      rw [coe_lqrQuadFun, hbell, hdare, hq]

/-- Standing `AssmDPSolvable` proof for the Erratum 1 counterexample `(erratum1L, erratum1L)`
with weight `lqrWeight 1`. -/
theorem erratum1_assmDPSolvable :
    AssmDPSolvable (lqrMDP erratum1L) (lqrMDP erratum1L) (lqrWeight 1) :=
  ⟨rfl, isDPSolvable_erratum1, isDPSolvable_erratum1⟩

private lemma erratum1_optValueFun_eq :
    optValueFun isDPSolvable_erratum1 = lqrQuadFun 1 1 1 one_pos Matrix.isSymm_one := by
  have hdet : Matrix.IsDetectable (√erratum1L.γ • erratum1L.A)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [erratum1L_A, smul_zero]
    exact Matrix.isSchurStable_zero.isDetectable 1
  have h := lqrQuadFun_eq_optValueFun_of_isDetectable erratum1L (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (by rw [erratum1L_Q, Matrix.transpose_one, Matrix.mul_one]) hdet
    isStabilizingDARE_erratum1 one_pos isDPSolvable_erratum1
  simpa only [erratum1_q_eq] using h.symm

/-- The counterexample `(erratum1L, erratum1L)` with `ℓ = 1` and `P = Phat = 1` satisfies ALL
standing hypotheses of `UnstrictAssmLQ` (including `IsStabilizingDARE` and `AssmDPSolvable`). -/
theorem unstrictAssmLQ_erratum1 :
    UnstrictAssmLQ erratum1L erratum1L 1 one_pos erratum1_assmDPSolvable 1 1 := by
  have hopt : optValueFun isDPSolvable_erratum1 = lqrQuadFun 1 1 1 one_pos Matrix.isSymm_one :=
    erratum1_optValueFun_eq
  have hgain : lqrGainMat erratum1L 1 = 0 := by
    rw [lqrGainMat_eq, erratum1L_A, Matrix.mul_zero, Matrix.mul_zero]
  have hb_sigma : lqrBSigma erratum1L erratum1L 1 ≤ 1 / erratum1L.γ := by
    rw [lqrBSigma_def, lqrNoiseCov_erratum1, Matrix.trace_one, Fintype.card_fin, erratum1L_γ]
    norm_num
  have hb_op : lqrBSigmaOp erratum1L erratum1L (lqrGainMat erratum1L 1)
      (lqrGainMat erratum1L 1) (lqrGainMat erratum1L 1) ≤ 1 / erratum1L.γ := by
    rw [lqrBSigmaOp_def, hgain, erratum1L_A, Matrix.mul_zero, sub_zero,
      Matrix.singularValue_zero, erratum1L_γ]
    norm_num
  exact ⟨isStabilizingDARE_erratum1, isStabilizingDARE_erratum1,
    by rw [AssmDPSolvable.origOptVal_def]; change optValueFun isDPSolvable_erratum1 = _;
       simp only [erratum1_q_eq]; exact hopt,
    by rw [AssmDPSolvable.hatOptVal_def]; change optValueFun isDPSolvable_erratum1 = _;
       simp only [erratum1_q_eq]; exact hopt,
    hb_sigma, hb_op⟩

/-- For any `κ : ℝ` and any Markov policy `π`, `π` is NOT `(κ, lqrWeight 1)`-stable in
`lqrMDP erratum1L` (`erratum1L` boundary counterexample). -/
theorem not_isPolicyStable_erratum1 (κ : ℝ) (π : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ))
    [IsMarkovKernel π] :
    ¬ IsPolicyStable (lqrMDP erratum1L) κ (lqrWeight 1) π := by
  intro hπ
  have hm_w : Measurable fun s' : Fin 1 → ℝ ↦ ENNReal.ofReal (lqrWeight 1 s') :=
    ENNReal.measurable_ofReal.comp (measurable_lqrWeight 1)
  have hdrift0 := hπ.drift 0
  have hw0 : lqrWeight (ns := 1) 1 0 = 1 := by simp [lqrWeight_apply]
  rw [hw0, mul_one] at hdrift0
  have hof : ∫⁻ s', ENNReal.ofReal (lqrWeight 1 s') ∂(policyNextKernel (lqrMDP erratum1L) π 0) ≤
      ENNReal.ofReal κ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hπ.integrable_weight 0)
      (ae_of_all _ fun s' ↦ zero_le_one.trans (one_le_lqrWeight zero_le_one s'))]
    exact ENNReal.ofReal_le_ofReal hdrift0
  rw [lintegral_policyNextKernel (lqrMDP erratum1L) π hm_w 0] at hof
  have hinner : ∀ a : Fin 1 → ℝ, (ENNReal.ofReal 2 : ℝ≥0∞) ≤
      ∫⁻ s', ENNReal.ofReal (lqrWeight 1 s') ∂((lqrMDP erratum1L).kernel (0, a)) := fun a ↦ by
    rw [lqrMDP_kernel_apply, erratum1L_A, erratum1L_B, Matrix.zero_mulVec, Matrix.one_mulVec,
      zero_add]
    change (ENNReal.ofReal 2 : ℝ≥0∞) ≤
      ∫⁻ s', ENNReal.ofReal (lqrWeight 1 s')
        ∂((symmDiracNoise (fun _ : Fin 1 ↦ 1)).map (fun w ↦ a + w))
    have hm_shift : Measurable fun w : Fin 1 → ℝ ↦ ENNReal.ofReal (lqrWeight 1 (a + w)) :=
      hm_w.comp (measurable_const_add a)
    rw [lintegral_map hm_w (by fun_prop), lintegral_symmDiracNoise _ hm_shift]
    have h4 : (4 : ℝ) ≤ lqrWeight 1 (a + fun _ : Fin 1 ↦ 1) +
        lqrWeight 1 (a + -(fun _ : Fin 1 ↦ 1)) := by
      have hsum : lqrWeight 1 (a + fun _ : Fin 1 ↦ 1) +
          lqrWeight 1 (a + -(fun _ : Fin 1 ↦ 1)) = 4 + 2 * (a 0) ^ 2 := by
        simp only [lqrWeight_apply, dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.neg_apply,
          one_mul]
        ring
      rw [hsum]; linarith [sq_nonneg (a 0)]
    have hhalf : (ENNReal.ofReal 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal 4 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos two_pos,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num
    rw [hhalf, ← mul_add, ← ENNReal.ofReal_add (zero_le_one.trans (one_le_lqrWeight zero_le_one _))
      (zero_le_one.trans (one_le_lqrWeight zero_le_one _))]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal h4) zero_le
  have hge2 : (ENNReal.ofReal 2 : ℝ≥0∞) ≤
      ∫⁻ a, ∫⁻ s', ENNReal.ofReal (lqrWeight 1 s') ∂((lqrMDP erratum1L).kernel (0, a))
        ∂(π 0) :=
    calc (ENNReal.ofReal 2 : ℝ≥0∞) = ∫⁻ _, (ENNReal.ofReal 2 : ℝ≥0∞) ∂(π 0) := by
          simp [lintegral_const, measure_univ]
      _ ≤ _ := lintegral_mono hinner
  have h2le : (2 : ℝ) ≤ κ := (ENNReal.ofReal_le_ofReal_iff hπ.κ_pos.le).mp (hge2.trans hof)
  have hlt2 : κ < 2 := by
    have hgk := hπ.γ_mul_κ_lt_one
    rw [lqrMDP_γ, erratum1L_γ] at hgk
    linarith
  linarith

/-- For any `κ : ℝ`, `AssmStability` fails for `(erratum1L, erratum1L)` at `lqrWeight 1`. -/
theorem not_assmStability_erratum1 (κ : ℝ) :
    ¬ AssmStability (lqrMDP erratum1L) (lqrMDP erratum1L) κ (lqrWeight 1)
      erratum1_assmDPSolvable := by
  intro hStab
  obtain ⟨π, _, hst⟩ := hStab.orig_nonempty
  obtain ⟨hmk, hπ_st⟩ := mem_policyStableSet_iff.mp hst
  exact not_isPolicyStable_erratum1 κ π hπ_st

/-- Strictness disproof (`main.tex:888, 897, 902-923`): `UnstrictAssmLQ` (with weak `≤ 1 / γ`
bounds) does NOT imply `∃ κ, AssmStability ...` even under all standing `AssmDPSolvable` and
`IsStabilizingDARE` hypotheses. -/
theorem not_unstrictAssmLQ_implies_assmStability :
    ¬ (∀ {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ) (hℓ : 0 < ℓ)
        (hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ))
        (P Phat : Matrix (Fin ns) (Fin ns) ℝ),
        UnstrictAssmLQ L Lhat ℓ hℓ hDP P Phat →
        ∃ κ : ℝ, AssmStability (lqrMDP L) (lqrMDP Lhat) κ (lqrWeight ℓ) hDP) := by
  intro hall
  obtain ⟨κ, hStab⟩ := hall erratum1L erratum1L 1 one_pos erratum1_assmDPSolvable 1 1
    unstrictAssmLQ_erratum1
  exact not_assmStability_erratum1 κ hStab

/-- Strictness disproof for `κ = lqrKappa`: `UnstrictAssmLQ` does NOT imply
`AssmStability ... (lqrKappa ...)`. -/
theorem not_unstrictAssmLQ_implies_assmStability_lqrKappa :
    ¬ (∀ {ns na : ℕ} (L Lhat : LQRModel ns na) (ℓ : ℝ) (hℓ : 0 < ℓ)
        (hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ))
        (P Phat : Matrix (Fin ns) (Fin ns) ℝ),
        UnstrictAssmLQ L Lhat ℓ hℓ hDP P Phat →
        AssmStability (lqrMDP L) (lqrMDP Lhat) (lqrKappa L Lhat ℓ P Phat) (lqrWeight ℓ) hDP) := by
  intro hall
  let _ := erratum1_assmDPSolvable.origDP
  exact not_assmStability_erratum1 (lqrKappa erratum1L erratum1L 1 1 1)
    (hall erratum1L erratum1L 1 one_pos erratum1_assmDPSolvable 1 1 unstrictAssmLQ_erratum1)

end NoiseAndErratum1

/-! ### 3. `Proposition 1` (`eq:LQ-bound`, `eq:LQ-bound-simple`, Certainty Equiv.) -/

section PropLQR

/-- Riccati mismatch matrix `D^\star` from `eq:Dstar` (`main.tex:942-948`). -/
def lqrDStar {ns na : ℕ} (L : LQRModel ns na) (Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix (Fin ns) (Fin ns) ℝ :=
  (L.Q + L.γ • L.Aᵀ * Phat * L.A -
    L.γ ^ 2 • L.Aᵀ * Phat * L.B * (L.R + L.γ • L.Bᵀ * Phat * L.B)⁻¹ *
      (L.Bᵀ * Phat * L.A)) - Phat

/-- Definitional expansion of `lqrDStar`. -/
theorem lqrDStar_def {ns na : ℕ} (L : LQRModel ns na) (Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    lqrDStar L Phat =
      (L.Q + L.γ • L.Aᵀ * Phat * L.A -
        L.γ ^ 2 • L.Aᵀ * Phat * L.B * (L.R + L.γ • L.Bᵀ * Phat * L.B)⁻¹ *
          (L.Bᵀ * Phat * L.A)) - Phat :=
  by rfl

/-- `lqrDStar L Phat = Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R Phat - Phat`. -/
theorem lqrDStar_eq_riccatiStep_sub {ns na : ℕ} (L : LQRModel ns na)
    (Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    lqrDStar L Phat = Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R Phat - Phat := by
  rw [lqrDStar_def, lqrRiccatiStep_eq]

/-- Symmetry of `lqrDStar L Phat` whenever `Phat.IsSymm`. -/
theorem isSymm_lqrDStar {ns na : ℕ} (L : LQRModel ns na) {Phat : Matrix (Fin ns) (Fin ns) ℝ}
    (hPhat : Phat.IsSymm) : (lqrDStar L Phat).IsSymm := by
  rw [lqrDStar_eq_riccatiStep_sub]
  exact (Matrix.isSymm_riccatiStep _ _ L.hQ_symm L.hR_symm hPhat).sub hPhat

/-- Policy-evaluation mismatch matrix `D^{\hat π^\star}` from `eq:Dpihatstar`
(`main.tex:951-956`). -/
def lqrDHatPiStar {ns na : ℕ} (L Lhat : LQRModel ns na) (Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix (Fin ns) (Fin ns) ℝ :=
  (L.Q + (lqrGainMat Lhat Phat)ᵀ * L.R * lqrGainMat Lhat Phat +
    L.γ • (L.A - L.B * lqrGainMat Lhat Phat)ᵀ * Phat *
      (L.A - L.B * lqrGainMat Lhat Phat)) - Phat

/-- Definitional expansion of `lqrDHatPiStar`. -/
theorem lqrDHatPiStar_def {ns na : ℕ} (L Lhat : LQRModel ns na)
    (Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    lqrDHatPiStar L Lhat Phat =
      (L.Q + (lqrGainMat Lhat Phat)ᵀ * L.R * lqrGainMat Lhat Phat +
        L.γ • (L.A - L.B * lqrGainMat Lhat Phat)ᵀ * Phat *
          (L.A - L.B * lqrGainMat Lhat Phat)) - Phat :=
  (rfl)

private lemma isSymm_conj_mul {m n : Type*} [Fintype m] (M : Matrix m n ℝ) {S : Matrix m m ℝ}
    (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

/-- Symmetry of `lqrDHatPiStar L Lhat Phat` whenever `Phat.IsSymm`. -/
theorem isSymm_lqrDHatPiStar {ns na : ℕ} (L Lhat : LQRModel ns na)
    {Phat : Matrix (Fin ns) (Fin ns) ℝ} (hPhat : Phat.IsSymm) :
    (lqrDHatPiStar L Lhat Phat).IsSymm := by
  rw [lqrDHatPiStar_def]
  have h1 : ((lqrGainMat Lhat Phat)ᵀ * L.R * lqrGainMat Lhat Phat).IsSymm :=
    isSymm_conj_mul _ L.hR_symm
  have h2 : (L.γ • (L.A - L.B * lqrGainMat Lhat Phat)ᵀ * Phat *
      (L.A - L.B * lqrGainMat Lhat Phat)).IsSymm := by
    rw [Matrix.smul_mul, Matrix.smul_mul]
    exact (isSymm_conj_mul (L.A - L.B * lqrGainMat Lhat Phat) hPhat).smul L.γ
  exact ((L.hQ_symm.add h1).add h2).sub hPhat

/-- Disturbance covariance trace mismatch `d_Σ = γ Tr((Σ_W - \hat Σ_W) \hat P)`
(`main.tex:964-965`). -/
def lqrDSigma {ns na : ℕ} (L Lhat : LQRModel ns na) (Phat : Matrix (Fin ns) (Fin ns) ℝ) : ℝ :=
  L.γ * ((lqrNoiseCov L - lqrNoiseCov Lhat) * Phat).trace

/-- Definitional expansion of `lqrDSigma`. -/
theorem lqrDSigma_def {ns na : ℕ} (L Lhat : LQRModel ns na) (Phat : Matrix (Fin ns) (Fin ns) ℝ) :
    lqrDSigma L Lhat Phat = L.γ * ((lqrNoiseCov L - lqrNoiseCov Lhat) * Phat).trace :=
  (rfl)

private lemma ereal_add_coe_left (x : EReal) (r : ℝ) :
    (r : EReal) + x + ((-r : ℝ) : EReal) = x := by
  rw [add_comm (r : EReal) x, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
    add_zero]

private lemma bellmanOptOpEReal_affineMDP_one {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] (M : MDP S A) (v : S → ℝ) (α₂ : ℝ) (s : S) :
    bellmanOptOpEReal (affineMDP M 1 α₂ one_pos) v s =
      (α₂ : EReal) + bellmanOptOpEReal M v s := by
  have hact : ∀ a : A, bellmanActionEReal (affineMDP M 1 α₂ one_pos) v s a =
      (α₂ : EReal) + bellmanActionEReal M v s a := fun a ↦ by
    rw [bellmanActionEReal_def, bellmanActionEReal_def, affineMDP_cost, affineMDP_kernel,
      affineMDP_γ, one_mul, EReal.coe_add]
    ac_rfl
  rw [bellmanOptOpEReal_def, bellmanOptOpEReal_def]
  simp_rw [hact]
  refine le_antisymm ?_ (le_iInf fun a ↦ add_le_add le_rfl (iInf_le _ a))
  have h1 : (⨅ a : A, ((α₂ : EReal) + bellmanActionEReal M v s a)) + ((-α₂ : ℝ) : EReal) ≤
      ⨅ a : A, bellmanActionEReal M v s a := by
    refine le_iInf fun a ↦ ?_
    calc (⨅ c : A, ((α₂ : EReal) + bellmanActionEReal M v s c)) + ((-α₂ : ℝ) : EReal)
        ≤ ((α₂ : EReal) + bellmanActionEReal M v s a) + ((-α₂ : ℝ) : EReal) :=
          add_le_add (iInf_le _ a) le_rfl
      _ = bellmanActionEReal M v s a := ereal_add_coe_left _ α₂
  have h2 := add_le_add h1 (le_refl (α₂ : EReal))
  rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h2
  exact h2.trans_eq (add_comm _ _)

/-- For `α₁ = 1` and any `α₂ : ℝ`, the greedy set of `affineMDP M 1 α₂ one_pos` at any
function `v` coincides with `greedySet M v` (`main.tex:1743`). -/
theorem greedySet_affineMDP_one {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (v : S → ℝ) (α₂ : ℝ) :
    greedySet (affineMDP M 1 α₂ one_pos) v = greedySet M v := by
  ext π
  simp only [mem_greedySet_iff]
  have hop : ∀ (hmk : IsMarkovKernel π) (s : S),
      bellmanOpEReal (affineMDP M 1 α₂ one_pos) π v s =
        (α₂ : EReal) + bellmanOpEReal M π v s := fun _ s ↦ by
    have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
    have hm_c : Measurable fun a ↦ M.cost (s, a) :=
      M.measurable_cost.comp measurable_prodMk_left
    have hb_c : ∀ a, M.cMin ≤ M.cost (s, a) := fun a ↦ M.cMin_le (s, a)
    rw [bellmanOpEReal_def, bellmanOpEReal_def, policyNextKernel_affineMDP, affineMDP_γ]
    simp only [affineMDP_cost, one_mul]
    rw [extIntegral_const_add hm_c hb_c α₂]
    ac_rfl
  constructor
  · rintro ⟨hmk, h⟩
    refine ⟨hmk, fun s ↦ ?_⟩
    have hs := h s
    rw [hop hmk s, bellmanOptOpEReal_affineMDP_one M v α₂ s] at hs
    simpa only [ereal_add_coe_left] using congrArg (· + ((-α₂ : ℝ) : EReal)) hs
  · rintro ⟨hmk, h⟩
    refine ⟨hmk, fun s ↦ ?_⟩
    rw [hop hmk s, bellmanOptOpEReal_affineMDP_one M v α₂ s, h s]

/-- For `α₁ = 1`, `AssmN1Alt M Mhat 1 α₂ κ one_pos w hDP ↔ AssmN1 M Mhat κ w hDP`. -/
theorem assmN1Alt_one_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M Mhat : MDP S A) (α₂ κ : ℝ) (w : S → ℝ) (hDP : AssmDPSolvable M Mhat w) :
    AssmN1Alt M Mhat 1 α₂ κ one_pos w hDP ↔ AssmN1 M Mhat κ w hDP := by
  rw [assmN1Alt_iff, assmN1_iff, greedySet_affineMDP_one M hDP.hatOptVal α₂]

private lemma spectralNorm_eq_realSpectralRadius_of_isSymm {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) : Matrix.spectralNorm D = D.realSpectralRadius := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, ← hD.realSpectralRadius_eq_l2_opNorm]

private lemma lqr_q_const_diff {ns na : ℕ} {L Lhat : LQRModel ns na} (hγ : Lhat.γ = L.γ)
    (Phat : Matrix (Fin ns) (Fin ns) ℝ) (α₂ : ℝ) :
    let qhat := Lhat.γ * (lqrNoiseCov Lhat * Phat).trace / (1 - Lhat.γ)
    L.γ * (qhat + (lqrNoiseCov L * Phat).trace) + α₂ - qhat =
      lqrDSigma L Lhat Phat + α₂ := by
  intro qhat
  have hqhat_eq : L.γ * (qhat + (lqrNoiseCov Lhat * Phat).trace) = qhat := by
    dsimp only [qhat]; rw [hγ]; field_simp [L.one_sub_γ_pos.ne']; ring
  rw [lqrDSigma_def, Matrix.sub_mul, Matrix.trace_sub]
  linarith [hqhat_eq]

private lemma lqr_bellmanMismatchPolicyAlpha_le {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) (α₂ : ℝ) :
    bellmanMismatchPolicyAlpha (lqrMDP L) (lqrMDP Lhat) 1 α₂ one_pos (one_le_lqrWeight hℓ.le)
        hLQ.piHatStar_isPolicyStable_orig hLQ.piHatStar_isPolicyStable_hat hDP.hatOptVal
        (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 ≤
      max ((lqrDHatPiStar L Lhat Phat).realSpectralRadius / ℓ)
        |lqrDSigma L Lhat Phat + α₂| := by
  have : IsPosWeight (lqrWeight (ns := ns) ℓ) := isPosWeight_lqrWeight hℓ.le
  set K := lqrGainMat Lhat Phat
  set πhat := lqrLinearPolicy K
  set hπM := hLQ.piHatStar_isPolicyStable_orig
  set hπH := hLQ.piHatStar_isPolicyStable_hat
  rw [bellmanMismatchPolicyAlpha_def, bellmanMismatchPolicy_def]
  refine (WeightedSupFun.norm_le_iff (le_max_of_le_right (abs_nonneg _))).mpr fun s ↦ ?_
  rw [WeightedSupFun.coe_sub, bellmanOpSub_apply, bellmanOpSub_apply]
  have hPhat_symm : Phat.IsSymm :=
    (Matrix.isStabilizingDARE_iff.mp hLQ.phat_dare).1.isHermitian.isSymm
  have hγ : Lhat.γ = L.γ := by simpa only [lqrMDP_γ] using hDP.γ_eq
  set qhat := Lhat.γ * (lqrNoiseCov Lhat * Phat).trace / (1 - Lhat.γ)
  have hVhat_fun : (hDP.hatOptVal : (Fin ns → ℝ) → ℝ) = fun s' ↦ s' ⬝ᵥ (Phat *ᵥ s') + qhat := by
    rw [hLQ.hat_opt_val_eq, coe_lqrQuadFun]
  have h1 : bellmanOpReal (affineMDP (lqrMDP L) 1 α₂ one_pos) πhat hDP.hatOptVal s =
      bellmanOpReal (lqrMDP L) πhat hDP.hatOptVal s + α₂ := by
    rw [bellmanOpReal_def, bellmanOpReal_def, policyNextKernel_affineMDP, affineMDP_γ,
      policyCost_affineMDP (lqrMDP L) 1 α₂ one_pos πhat (hπM.integrable_cost s), one_mul]
    ring
  have h2 : bellmanOpReal (lqrMDP Lhat) πhat hDP.hatOptVal s = s ⬝ᵥ (Phat *ᵥ s) + qhat := by
    have hg := (mem_greedySet_iff.mp hLQ.piHatStar_mem_greedySet).2 s
    have hint := integrable_of_measurable_weightedSupFun (hπH.integrable_weight s)
      (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
    rw [bellmanOpEReal_eq_coe_real (lqrMDP Lhat) πhat (hπH.integrable_cost s) hint,
      hDP.hatOptVal_def, bellmanOptOpEReal_optValueFun hDP.hatDP s, ← hDP.hatOptVal_def,
      EReal.coe_eq_coe_iff] at hg
    rw [hg, hVhat_fun]
  rw [h1, h2, hVhat_fun, bellmanOpReal_lqrLinearPolicy]
  have hdiff : (s ⬝ᵥ ((L.Q + Kᵀ * L.R * K + L.γ • (L.A - L.B * K)ᵀ * Phat *
      (L.A - L.B * K)) *ᵥ s) + L.γ * (qhat + (lqrNoiseCov L * Phat).trace) + α₂) -
      (s ⬝ᵥ (Phat *ᵥ s) + qhat) =
      s ⬝ᵥ ((lqrDHatPiStar L Lhat Phat) *ᵥ s) + (lqrDSigma L Lhat Phat + α₂) := by
    have hq := lqr_q_const_diff hγ Phat α₂
    change _ = _ at hq
    rw [lqrDHatPiStar_def, Matrix.sub_mulVec, dotProduct_sub]
    dsimp only [K]
    linarith [hq]
  rw [hdiff]
  have hbd := abs_dotProduct_mulVec_add_le_lqrWeight (lqrDHatPiStar L Lhat Phat)
    (lqrDSigma L Lhat Phat + α₂) ℓ hℓ s
  rwa [spectralNorm_eq_realSpectralRadius_of_isSymm (isSymm_lqrDHatPiStar L Lhat hPhat_symm)]
    at hbd

private lemma lqr_bellmanOptMismatchERealAlpha_le {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ}
    {hℓ : 0 < ℓ} {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) (α₂ : ℝ) :
    (bellmanOptMismatchERealAlpha (lqrMDP L) (lqrMDP Lhat) 1 α₂ one_pos (lqrWeight ℓ)
        hDP.hatOptVal).toReal ≤
      max ((lqrDStar L Phat).realSpectralRadius / ℓ) |lqrDSigma L Lhat Phat + α₂| := by
  have hPhat_psd : Phat.PosSemidef := (Matrix.isStabilizingDARE_iff.mp hLQ.phat_dare).1
  have hPhat_symm : Phat.IsSymm := hPhat_psd.isHermitian.isSymm
  have hγ : Lhat.γ = L.γ := by simpa only [lqrMDP_γ] using hDP.γ_eq
  set qhat := Lhat.γ * (lqrNoiseCov Lhat * Phat).trace / (1 - Lhat.γ)
  have hVhat_fun : (hDP.hatOptVal : (Fin ns → ℝ) → ℝ) = fun s' ↦ s' ⬝ᵥ (Phat *ᵥ s') + qhat := by
    rw [hLQ.hat_opt_val_eq, coe_lqrQuadFun]
  set C := max ((lqrDStar L Phat).realSpectralRadius / ℓ) |lqrDSigma L Lhat Phat + α₂|
  have hle_enn : bellmanOptMismatchERealAlpha (lqrMDP L) (lqrMDP Lhat) 1 α₂ one_pos
      (lqrWeight ℓ) hDP.hatOptVal ≤ ENNReal.ofReal C := by
    rw [bellmanOptMismatchERealAlpha_def, bellmanOptMismatchEReal_def]
    refine iSup_le fun s ↦ ?_
    have hopt_L : bellmanOptOpEReal (affineMDP (lqrMDP L) 1 α₂ one_pos) hDP.hatOptVal s =
        ((s ⬝ᵥ (Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R Phat *ᵥ s) +
          L.γ * (qhat + (lqrNoiseCov L * Phat).trace) + α₂ : ℝ) : EReal) := by
      rw [bellmanOptOpEReal_affineMDP_one (lqrMDP L) hDP.hatOptVal α₂ s, hVhat_fun,
        bellmanOptOpEReal_lqrQuadFun L hPhat_psd qhat s, ← EReal.coe_add]
      congr 1; ring
    have hopt_H : bellmanOptOpEReal (lqrMDP Lhat) hDP.hatOptVal s =
        ((s ⬝ᵥ (Phat *ᵥ s) + qhat : ℝ) : EReal) := by
      rw [hDP.hatOptVal_def, bellmanOptOpEReal_optValueFun hDP.hatDP s, ← hDP.hatOptVal_def,
        hVhat_fun]
    have h1_nt : bellmanOptOpEReal (affineMDP (lqrMDP L) 1 α₂ one_pos) hDP.hatOptVal s ≠ ⊤ := by
      rw [hopt_L]; exact EReal.coe_ne_top _
    have h1_nb : bellmanOptOpEReal (affineMDP (lqrMDP L) 1 α₂ one_pos) hDP.hatOptVal s ≠ ⊥ := by
      rw [hopt_L]; exact EReal.coe_ne_bot _
    have h2_nt : bellmanOptOpEReal (lqrMDP Lhat) hDP.hatOptVal s ≠ ⊤ := by
      rw [hopt_H]; exact EReal.coe_ne_top _
    have h2_nb : bellmanOptOpEReal (lqrMDP Lhat) hDP.hatOptVal s ≠ ⊥ := by
      rw [hopt_H]; exact EReal.coe_ne_bot _
    have hw_pos : ¬ lqrWeight ℓ s ≤ 0 := not_le.mpr (pos_lqrWeight hℓ.le s)
    simp only [h1_nt, h1_nb, h2_nt, h2_nb, hw_pos, or_self, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pos_lqrWeight hℓ.le s)).mpr ?_)
    rw [bellmanOptOpReal_def, bellmanOptOpReal_def, hopt_L, hopt_H, EReal.toReal_coe,
      EReal.toReal_coe]
    have hdiff : (s ⬝ᵥ (Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R Phat *ᵥ s) +
        L.γ * (qhat + (lqrNoiseCov L * Phat).trace) + α₂) - (s ⬝ᵥ (Phat *ᵥ s) + qhat) =
        s ⬝ᵥ ((lqrDStar L Phat) *ᵥ s) + (lqrDSigma L Lhat Phat + α₂) := by
      have hq := lqr_q_const_diff hγ Phat α₂
      change _ = _ at hq
      rw [lqrDStar_eq_riccatiStep_sub, Matrix.sub_mulVec, dotProduct_sub]
      linarith [hq]
    rw [hdiff]
    have hbd := abs_dotProduct_mulVec_add_le_lqrWeight (lqrDStar L Phat)
      (lqrDSigma L Lhat Phat + α₂) ℓ hℓ s
    rwa [spectralNorm_eq_realSpectralRadius_of_isSymm (isSymm_lqrDStar L hPhat_symm)] at hbd
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (le_max_of_le_right (abs_nonneg _)))

/-- `Proposition 1` (`eq:LQ-bound`, `main.tex:926-939`): for any `α₂ : ℝ`, under
`AssmDPSolvable` and `AssmLQ`,
`‖V^{\hat π^\star} - V^\star‖_w ≤ (1 / (1 - γ κ)) (max (ρ(D^\star) / ℓ) |d_Σ + α₂| +
max (ρ(D^{\hat π^\star}) / ℓ) |d_Σ + α₂|)`. -/
theorem prop_LQR {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) (α₂ : ℝ) :
    ‖policyValueFun (lqrMDP L) (one_le_lqrWeight hℓ.le) hLQ.piHatStar_isPolicyStable_orig -
        hDP.origOptVal‖ ≤
      (1 / (1 - L.γ * lqrKappa L Lhat ℓ P Phat)) *
        (max ((lqrDStar L Phat).realSpectralRadius / ℓ) |lqrDSigma L Lhat Phat + α₂| +
          max ((lqrDHatPiStar L Lhat Phat).realSpectralRadius / ℓ)
            |lqrDSigma L Lhat Phat + α₂|) := by
  have ⟨hStab, hN1⟩ := lem_LQ hLQ
  have hN1Alt : AssmN1Alt (lqrMDP L) (lqrMDP Lhat) 1 α₂ (lqrKappa L Lhat ℓ P Phat) one_pos
      (lqrWeight ℓ) hDP :=
    (assmN1Alt_one_iff (lqrMDP L) (lqrMDP Lhat) α₂ (lqrKappa L Lhat ℓ P Phat)
      (lqrWeight ℓ) hDP).mpr hN1
  have hmain := thm_alpha_beta_part2 (one_le_lqrWeight hℓ.le) 1 α₂ one_pos hDP hStab hN1Alt
    hLQ.piHatStar_mem_greedySet hLQ.piHatStar_isPolicyStable_orig hLQ.piHatStar_isPolicyStable_hat
  rw [one_mul, lqrMDP_γ] at hmain
  have h1γ_nn : 0 ≤ 1 / (1 - L.γ * lqrKappa L Lhat ℓ P Phat) :=
    div_nonneg zero_le_one (sub_pos.mpr hLQ.γ_mul_κ_lt_one).le
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ h1γ_nn)
  rw [add_comm (max ((lqrDStar L Phat).realSpectralRadius / ℓ) |lqrDSigma L Lhat Phat + α₂|) _]
  exact add_le_add (lqr_bellmanMismatchPolicyAlpha_le hLQ α₂)
    (lqr_bellmanOptMismatchERealAlpha_le hLQ α₂)

/-- Simplified LQR approximation bound (`eq:LQ-bound-simple`, `main.tex:967-975`), obtained by
setting `α₂ = -d_Σ`. -/
theorem prop_LQR_simple {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat) :
    ‖policyValueFun (lqrMDP L) (one_le_lqrWeight hℓ.le) hLQ.piHatStar_isPolicyStable_orig -
        hDP.origOptVal‖ ≤
      (1 / (ℓ * (1 - L.γ * lqrKappa L Lhat ℓ P Phat))) *
        ((lqrDStar L Phat).realSpectralRadius +
          (lqrDHatPiStar L Lhat Phat).realSpectralRadius) := by
  have h := prop_LQR hLQ (-(lqrDSigma L Lhat Phat))
  have h0 : lqrDSigma L Lhat Phat + -(lqrDSigma L Lhat Phat) = 0 := add_neg_cancel _
  rw [h0, abs_zero,
    max_eq_left (div_nonneg (Matrix.realSpectralRadius_nonneg _) hℓ.le),
    max_eq_left (div_nonneg (Matrix.realSpectralRadius_nonneg _) hℓ.le)] at h
  refine h.trans_eq ?_
  have h1γ : 1 - L.γ * lqrKappa L Lhat ℓ P Phat ≠ 0 := (sub_pos.mpr hLQ.γ_mul_κ_lt_one).ne'
  field_simp [hℓ.ne', h1γ]

/-- Vanishing of `lqrDStar` when `(A, B, Q, R, γ)` of `L` and `Lhat` match and `Phat` solves
the DARE of `Lhat`. -/
theorem lqrDStar_eq_zero_of_eq {ns na : ℕ} {L Lhat : LQRModel ns na}
    {Phat : Matrix (Fin ns) (Fin ns) ℝ} (hA : Lhat.A = L.A) (hB : Lhat.B = L.B)
    (hQ : Lhat.Q = L.Q) (hR : Lhat.R = L.R) (hγ : Lhat.γ = L.γ)
    (hPhat : Matrix.IsStabilizingDARE (√Lhat.γ • Lhat.A) (√Lhat.γ • Lhat.B) Lhat.Q Lhat.R Phat) :
    lqrDStar L Phat = 0 := by
  rw [lqrDStar_eq_riccatiStep_sub, ← hA, ← hB, ← hQ, ← hR, ← hγ,
    (Matrix.isStabilizingDARE_iff.mp hPhat).2.1, sub_self]

/-- Vanishing of `lqrDHatPiStar` when `(A, B, Q, R, γ)` of `L` and `Lhat` match and `Phat`
solves the DARE of `Lhat`. -/
theorem lqrDHatPiStar_eq_zero_of_eq {ns na : ℕ} {L Lhat : LQRModel ns na}
    {Phat : Matrix (Fin ns) (Fin ns) ℝ} (hA : Lhat.A = L.A) (hB : Lhat.B = L.B)
    (hQ : Lhat.Q = L.Q) (hR : Lhat.R = L.R) (hγ : Lhat.γ = L.γ)
    (hPhat : Matrix.IsStabilizingDARE (√Lhat.γ • Lhat.A) (√Lhat.γ • Lhat.B) Lhat.Q Lhat.R Phat) :
    lqrDHatPiStar L Lhat Phat = 0 := by
  obtain ⟨hPhat_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp hPhat
  rw [lqrDHatPiStar_def, ← hA, ← hB, ← hQ, ← hR, ← hγ]
  have hcomp : Lhat.Q + (lqrGainMat Lhat Phat)ᵀ * Lhat.R * lqrGainMat Lhat Phat +
      Lhat.γ • (Lhat.A - Lhat.B * lqrGainMat Lhat Phat)ᵀ * Phat *
        (Lhat.A - Lhat.B * lqrGainMat Lhat Phat) =
      Matrix.riccatiStep (√Lhat.γ • Lhat.A) (√Lhat.γ • Lhat.B) Lhat.Q Lhat.R Phat := by
    rw [Matrix.riccatiStep_eq_joseph _ _ Lhat.hQ_psd Lhat.hR_pd hPhat_psd, lqrGainMat_def]
    have hsm : √Lhat.γ • Lhat.A - (√Lhat.γ • Lhat.B) *
        Matrix.lqrGain (√Lhat.γ • Lhat.A) (√Lhat.γ • Lhat.B) Lhat.R Phat =
        √Lhat.γ • (Lhat.A - Lhat.B *
          Matrix.lqrGain (√Lhat.γ • Lhat.A) (√Lhat.γ • Lhat.B) Lhat.R Phat) := by
      rw [Matrix.smul_mul, smul_sub]
    rw [hsm]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Lhat.sqrt_γ_mul_sqrt_γ]
  rw [hcomp, hdare, sub_self]

/-- Certainty equivalence remark (`main.tex:982-984`): when `Lhat` matches `L` on `(A, B, Q, R)`
(e.g., when `Lhat` differs from `L` only in its noise distribution / covariance `Σ_W`),
`‖V^{\hat π^\star} - V^\star‖_w = 0`. -/
theorem lqr_certainty_equivalence {ns na : ℕ} {L Lhat : LQRModel ns na} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight ℓ)}
    {P Phat : Matrix (Fin ns) (Fin ns) ℝ} (hLQ : AssmLQ L Lhat ℓ hℓ hDP P Phat)
    (hA : Lhat.A = L.A) (hB : Lhat.B = L.B) (hQ : Lhat.Q = L.Q) (hR : Lhat.R = L.R) :
    ‖policyValueFun (lqrMDP L) (one_le_lqrWeight hℓ.le) hLQ.piHatStar_isPolicyStable_orig -
        hDP.origOptVal‖ = 0 := by
  have : IsPosWeight (lqrWeight (ns := ns) ℓ) := isPosWeight_lqrWeight hℓ.le
  have hγ : Lhat.γ = L.γ := by simpa only [lqrMDP_γ] using hDP.γ_eq
  have h1 : lqrDStar L Phat = 0 := lqrDStar_eq_zero_of_eq hA hB hQ hR hγ hLQ.phat_dare
  have h2 : lqrDHatPiStar L Lhat Phat = 0 :=
    lqrDHatPiStar_eq_zero_of_eq hA hB hQ hR hγ hLQ.phat_dare
  have hb := prop_LQR_simple hLQ
  rw [h1, h2, Matrix.realSpectralRadius_zero, add_zero, mul_zero] at hb
  exact le_antisymm hb (norm_nonneg _)

end PropLQR

/-! ### 4. Section 4.5 Model-Instability and Joint Non-Vacuity Witness -/

section ModelInstabilityAndWitness

/-- Section 4.5 (`main.tex:990-991`): whenever `0 < na`, the LQR MDP `lqrMDP L` fails
`(κBar, wBar)`-model stability for every `κBar : ℝ` and every weight function `wBar`. -/
theorem not_isModelStable_lqrMDP {ns na : ℕ} (hna : 0 < na) (L : LQRModel ns na) (κBar : ℝ)
    (wBar : (Fin ns → ℝ) → ℝ) :
    ¬ IsModelStable (lqrMDP L) κBar wBar := by
  intro hM
  obtain ⟨cMax, _, hbdd⟩ := hM.cost_bdd
  let i₀ : Fin na := ⟨0, hna⟩
  have hR_pos : 0 < L.R i₀ i₀ := L.hR_pd.diag_pos
  let t : ℝ := Real.sqrt ((|cMax * wBar 0| + 1) / L.R i₀ i₀)
  have ht_sq : t ^ 2 = (|cMax * wBar 0| + 1) / L.R i₀ i₀ :=
    Real.sq_sqrt (div_nonneg (by positivity) hR_pos.le)
  have hs := hbdd 0 (Pi.single i₀ t)
  rw [lqrMDP_cost, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hs
  have hquad : Pi.single i₀ t ⬝ᵥ (L.R *ᵥ Pi.single i₀ t) = t ^ 2 * L.R i₀ i₀ := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply]
    simp [sq, mul_comm, mul_left_comm]
  rw [hquad, ht_sq, div_mul_cancel₀ _ hR_pos.ne'] at hs
  have hgt : |cMax * wBar 0| + 1 ≤ cMax * wBar 0 :=
    (le_abs_self (|cMax * wBar 0| + 1)).trans hs
  linarith [le_abs_self (cMax * wBar 0)]

private lemma measurable_quad_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun x : Fin n → ℝ ↦ x ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

private lemma isStabilizingDARE_of_B_zero {ns na : ℕ} (L : LQRModel ns na)
    (hB : L.B = 0) {r cQ : ℝ} (hA : L.A = r • (1 : Matrix (Fin ns) (Fin ns) ℝ))
    (hQ : L.Q = cQ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) (hcQ : 0 < cQ)
    (hr : |√L.γ * r| < 1) :
    let P : Matrix (Fin ns) (Fin ns) ℝ := ((1 - L.γ * r ^ 2)⁻¹ * cQ) • 1
    P.PosDef ∧
      Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P := by
  have hr2 : L.γ * r ^ 2 < 1 := by
    have h1 : |√L.γ * r| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hr (abs_nonneg _) (by norm_num)
    simpa only [sq_abs, mul_pow, Real.sq_sqrt L.γ_nonneg, one_pow] using h1
  have hden_pos : 0 < 1 - L.γ * r ^ 2 := sub_pos.mpr hr2
  let cP : ℝ := (1 - L.γ * r ^ 2)⁻¹ * cQ
  let P : Matrix (Fin ns) (Fin ns) ℝ := cP • 1
  have hP_pd : P.PosDef := Matrix.PosDef.one.smul (mul_pos (inv_pos.mpr hden_pos) hcQ)
  refine ⟨hP_pd, Matrix.isStabilizingDARE_iff.mpr ?_⟩
  have hB0 : √L.γ • L.B = 0 := by rw [hB, smul_zero]
  have hricc : Matrix.riccatiStep (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P = P := by
    rw [Matrix.riccatiStep_def, hB0, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero, hA, hQ]
    simp only [P, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, ← add_smul]
    have hcoeff : cQ + √L.γ * r * cP * (√L.γ * r) = cP := by
      have hsq : √L.γ * r * cP * (√L.γ * r) = L.γ * r ^ 2 * cP := by
        calc √L.γ * r * cP * (√L.γ * r) = (√L.γ * √L.γ) * r ^ 2 * cP := by ring
          _ = L.γ * r ^ 2 * cP := by rw [L.sqrt_γ_mul_sqrt_γ]
      rw [hsq]
      dsimp only [cP]
      field_simp [hden_pos.ne']
      ring
    rw [hcoeff]
  have hgain : Matrix.lqrGain (√L.γ • L.A) (√L.γ • L.B) L.R P = 0 := by
    rw [Matrix.lqrGain_def, hB0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero]
  refine ⟨hP_pd.posSemidef, hricc, ?_⟩
  rw [hgain, hB0, Matrix.zero_mul, sub_zero, hA, smul_smul]
  exact Matrix.isSchurStable_smul_one hr

private lemma detectable_and_Q_fac_of_scalar {ns na : ℕ} (L : LQRModel ns na)
    {r cQ : ℝ} (hA : L.A = r • (1 : Matrix (Fin ns) (Fin ns) ℝ))
    (hQ : L.Q = cQ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) (hcQ : 0 ≤ cQ)
    (hr : |√L.γ * r| < 1) :
    let C : Matrix (Fin ns) (Fin ns) ℝ := √cQ • 1
    L.Q = Cᵀ * C ∧ Matrix.IsDetectable (√L.γ • L.A) C := by
  refine ⟨?_, ?_⟩
  · rw [hQ, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Real.mul_self_sqrt hcQ]
  · rw [hA, smul_smul]
    exact (Matrix.isSchurStable_smul_one hr).isDetectable _

private lemma optValueFun_eq_lqrQuadFun_of_scalar {ns na : ℕ} (L : LQRModel ns na)
    {r cQ : ℝ} (hA : L.A = r • (1 : Matrix (Fin ns) (Fin ns) ℝ))
    (hQ : L.Q = cQ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) (hcQ : 0 ≤ cQ)
    (hr : |√L.γ * r| < 1) {P : Matrix (Fin ns) (Fin ns) ℝ}
    (hP : Matrix.IsStabilizingDARE (√L.γ • L.A) (√L.γ • L.B) L.Q L.R P)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hDP : IsDPSolvable (lqrMDP L) (lqrWeight ℓ)) :
    optValueFun hDP = lqrQuadFun P (L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)) ℓ hℓ
      (Matrix.isStabilizingDARE_iff.mp hP).1.isHermitian.isSymm := by
  obtain ⟨hQ_fac, hdet⟩ := detectable_and_Q_fac_of_scalar L hA hQ hcQ hr
  exact (lqrQuadFun_eq_optValueFun_of_isDetectable L _ hQ_fac hdet hP hℓ hDP).symm

private lemma singularValue_zero_smul_one_sq {n : ℕ} [NeZero n] (r : ℝ) :
    (r • (1 : Matrix (Fin n) (Fin n) ℝ)).singularValue 0 ^ 2 = r ^ 2 := by
  rw [Matrix.singularValue_zero_eq_spectralNorm,
    spectralNorm_eq_realSpectralRadius_of_isSymm (Matrix.isSymm_one.smul _),
    Matrix.realSpectralRadius_smul, Matrix.realSpectralRadius_one]
  simp [sq_abs]

private lemma isDPSolvable_of_B_zero {ns na : ℕ} (L : LQRModel ns na)
    (hB : L.B = 0) {r cQ : ℝ} (hA : L.A = r • (1 : Matrix (Fin ns) (Fin ns) ℝ))
    (hQ : L.Q = cQ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) (hcQ : 0 < cQ)
    (hr : |√L.γ * r| < 1) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsDPSolvable (lqrMDP L) (lqrWeight ℓ) := by
  have hkern : ∀ (s : Fin ns → ℝ) (a : Fin na → ℝ),
      (lqrMDP L).kernel (s, a) = (lqrMDP L).kernel (s, 0) := fun s a ↦ by
    simp only [lqrMDP_kernel_apply, hB, Matrix.zero_mulVec]
  obtain ⟨hP_pd, hP_dare⟩ := isStabilizingDARE_of_B_zero L hB hA hQ hcQ hr
  let P : Matrix (Fin ns) (Fin ns) ℝ := ((1 - L.γ * r ^ 2)⁻¹ * cQ) • 1
  have hopt_val : ∀ v ∈ valueSet (lqrMDP L) (lqrWeight ℓ),
      let v0 : (Fin ns → ℝ) → ℝ := fun s ↦
        s ⬝ᵥ (L.Q *ᵥ s) + L.γ * ∫ s', v s' ∂((lqrMDP L).kernel (s, 0))
      (∀ s, bellmanOptOpEReal (lqrMDP L) v s = (v0 s : EReal)) ∧
        ∃ v' ∈ valueSet (lqrMDP L) (lqrWeight ℓ), ∀ s, v' s = v0 s := by
    intro v hv v0
    obtain ⟨hv_m, hv_lb⟩ := mem_valueSet_iff.mp hv
    obtain ⟨C, hC_nn, hv_bdd⟩ := v.bdd
    have hact : ∀ (s : Fin ns → ℝ) (a : Fin na → ℝ),
        bellmanActionEReal (lqrMDP L) v s a = ((v0 s + a ⬝ᵥ (L.R *ᵥ a) : ℝ) : EReal) :=
      fun s a ↦ by
        rw [bellmanActionEReal_def, lqrMDP_cost, lqrMDP_γ,
          extIntegral_eq_coe_integral (integrable_of_valueSet L hv s a), hkern s a,
          ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; dsimp only [v0]; ring
    have hbell : ∀ s, bellmanOptOpEReal (lqrMDP L) v s = (v0 s : EReal) := fun s ↦ by
      rw [bellmanOptOpEReal_def]
      simp_rw [hact s]
      refine le_antisymm ((iInf_le _ 0).trans_eq (by simp))
        (le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr ?_)
      have haa : 0 ≤ a ⬝ᵥ (L.R *ᵥ a) := by
        simpa only [star_trivial] using L.hR_psd.dotProduct_mulVec_nonneg a
      linarith
    have hmeas_int : Measurable fun s ↦ ∫ s', v s' ∂((lqrMDP L).kernel (s, 0)) := by
      have : IsMarkovKernel (openLoopPolicy (S := Fin ns → ℝ) (0 : Fin na → ℝ)) := inferInstance
      have : IsMarkovKernel (policyNextKernel (lqrMDP L) (openLoopPolicy 0)) :=
        isMarkovKernel_policyNextKernel _ _
      have heq : (fun s ↦ ∫ s', v s' ∂((lqrMDP L).kernel (s, 0))) =
          fun s ↦ ∫ s', v s' ∂(policyNextKernel (lqrMDP L) (openLoopPolicy 0) s) := by
        funext s; rw [policyNextKernel_openLoopPolicy]
      have hf : StronglyMeasurable
          (Function.uncurry fun (_ : Fin ns → ℝ) (s' : Fin ns → ℝ) ↦ v s') :=
        (hv_m.comp measurable_snd).stronglyMeasurable
      rw [heq]
      exact (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right hf).measurable
    have hv0_m : Measurable v0 :=
      (measurable_quad_form L.Q).add (measurable_const.mul hmeas_int)
    have hv0_lb : ∀ s, 0 ≤ v0 s := fun s ↦ by
      have hss : 0 ≤ s ⬝ᵥ (L.Q *ᵥ s) := by
        simpa only [star_trivial] using L.hQ_psd.dotProduct_mulVec_nonneg s
      have hint : 0 ≤ ∫ s', v s' ∂((lqrMDP L).kernel (s, 0)) :=
        integral_nonneg (fun s' ↦ by simpa only [lqrMDP_cMinDiv] using hv_lb s' : ∀ s', 0 ≤ v s')
      exact add_nonneg hss (mul_nonneg L.γ_nonneg hint)
    have hw_fun : lqrWeight (ns := ns) ℓ =
        fun s' ↦ s' ⬝ᵥ ((ℓ • (1 : Matrix (Fin ns) (Fin ns) ℝ)) *ᵥ s') + 1 :=
      funext (lqrWeight_eq_quad ℓ)
    let C1 : ℝ := max (1 + ℓ * (lqrNoiseCov L).trace) (Matrix.spectralNorm L.A ^ 2)
    let K_bd : ℝ := Matrix.spectralNorm L.Q / ℓ + L.γ * (C * C1)
    have hK_nn : 0 ≤ K_bd :=
      add_nonneg (div_nonneg (Matrix.spectralNorm_nonneg _) hℓ.le)
        (mul_nonneg L.γ_nonneg (mul_nonneg hC_nn (le_max_of_le_right (sq_nonneg _))))
    have hv0_bdd : ∀ s, |v0 s| ≤ K_bd * lqrWeight ℓ s := fun s ↦ by
      have hw_int : ∫ s', lqrWeight ℓ s' ∂((lqrMDP L).kernel (s, 0)) ≤ C1 * lqrWeight ℓ s := by
        rw [hw_fun, integral_quad_lqrKernel, hB, Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, trace_lqrNoiseCov_smul_one]
        have hdot_nn : 0 ≤ s ⬝ᵥ s := by
          simpa only [star_trivial] using dotProduct_self_star_nonneg s
        have hn : (L.A *ᵥ s) ⬝ᵥ (L.A *ᵥ s) ≤ C1 * (s ⬝ᵥ s) :=
          (mulVec_dotProduct_mulVec_le_spectralNorm_sq L.A s).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hdot_nn)
        have h1 : 1 + ℓ * (lqrNoiseCov L).trace ≤ C1 := le_max_left _ _
        rw [← hw_fun, lqrWeight_apply]
        nlinarith [hℓ.le]
      have hint_abs : |∫ s', v s' ∂((lqrMDP L).kernel (s, 0))| ≤ C * (C1 * lqrWeight ℓ s) := by
        have hint_v := integrable_of_valueSet L hv s 0
        have hint_w : Integrable (fun s' ↦ C * lqrWeight ℓ s') ((lqrMDP L).kernel (s, 0)) := by
          rw [hw_fun]; exact (integrable_quad_lqrKernel L (ℓ • 1) 1 s 0).const_mul C
        calc |∫ s', v s' ∂((lqrMDP L).kernel (s, 0))|
            ≤ ∫ s', |v s'| ∂((lqrMDP L).kernel (s, 0)) := abs_integral_le_integral_abs
          _ ≤ ∫ s', C * lqrWeight ℓ s' ∂((lqrMDP L).kernel (s, 0)) :=
              integral_mono hint_v.abs hint_w hv_bdd
          _ = C * ∫ s', lqrWeight ℓ s' ∂((lqrMDP L).kernel (s, 0)) := integral_const_mul _ _
          _ ≤ C * (C1 * lqrWeight ℓ s) := mul_le_mul_of_nonneg_left hw_int hC_nn
      have hQ_bd : |s ⬝ᵥ (L.Q *ᵥ s)| ≤ (Matrix.spectralNorm L.Q / ℓ) * lqrWeight ℓ s := by
        have h := abs_dotProduct_mulVec_add_le_lqrWeight L.Q 0 ℓ hℓ s
        rwa [add_zero, abs_zero,
          max_eq_left (div_nonneg (Matrix.spectralNorm_nonneg _) hℓ.le)] at h
      calc |v0 s|
          ≤ |s ⬝ᵥ (L.Q *ᵥ s)| + L.γ * |∫ s', v s' ∂((lqrMDP L).kernel (s, 0))| := by
            simpa only [abs_mul, abs_of_nonneg L.γ_nonneg] using
              abs_add_le (s ⬝ᵥ (L.Q *ᵥ s)) (L.γ * ∫ s', v s' ∂((lqrMDP L).kernel (s, 0)))
        _ ≤ (Matrix.spectralNorm L.Q / ℓ) * lqrWeight ℓ s +
              L.γ * (C * (C1 * lqrWeight ℓ s)) :=
            add_le_add hQ_bd (mul_le_mul_of_nonneg_left hint_abs L.γ_nonneg)
        _ = K_bd * lqrWeight ℓ s := by dsimp only [K_bd]; ring
    let v' := weightedSupFunOf v0 hK_nn hv0_bdd
    have hv'_eq : (v' : (Fin ns → ℝ) → ℝ) = v0 := funext (weightedSupFunOf_apply v0 hK_nn hv0_bdd)
    exact ⟨hbell, ⟨v', mem_valueSet_iff.mpr ⟨hv'_eq ▸ hv0_m, fun s ↦ by
      simpa only [lqrMDP_cMinDiv, hv'_eq] using hv0_lb s⟩, fun s ↦ weightedSupFunOf_apply _ _ _ s⟩⟩
  refine ⟨fun v hv s ↦ by rw [(hopt_val v hv).1 s]; exact EReal.coe_ne_top _,
    fun v hv ↦ by
      obtain ⟨v', hv'_mem, hv'_eq⟩ := (hopt_val v hv).2
      refine ⟨v', hv'_mem, fun s ↦ ?_⟩
      rw [bellmanOptOpReal_def, (hopt_val v hv).1 s, EReal.toReal_coe, hv'_eq s],
    ?_⟩
  let q := L.γ * (lqrNoiseCov L * P).trace / (1 - L.γ)
  have hP_symm : P.IsSymm := hP_pd.isHermitian.isSymm
  have hq_nn : 0 ≤ q :=
    div_nonneg (mul_nonneg L.γ_nonneg (trace_lqrNoiseCov_mul_nonneg L hP_pd.posSemidef))
      L.one_sub_γ_pos.le
  refine ⟨lqrQuadFun P q ℓ hℓ hP_symm,
    lqrQuadFun_mem_valueSet L hP_pd.posSemidef hq_nn hℓ, ?_, ?_, ?_⟩
  · obtain ⟨hQ_fac, hdet⟩ := detectable_and_Q_fac_of_scalar L hA hQ hcQ.le hr
    intro π _ s
    simpa only [lqrQuadFun_apply] using
      le_valueFn_of_isStabilizingDARE_of_isDetectable L (√cQ • 1) hQ_fac hdet hP_dare π s
  · refine ⟨lqrLinearPolicy (lqrGainMat L P), instIsMarkovKernelLqrLinearPolicy _, fun s ↦ ?_⟩
    simpa only [lqrQuadFun_apply] using valueFn_lqrGain_of_isStabilizingDARE L hP_dare s
  · intro s
    have hdare := (Matrix.isStabilizingDARE_iff.mp hP_dare).2.1
    have hq_eq : L.γ * (q + (lqrNoiseCov L * P).trace) = q := by
      dsimp only [q]; field_simp [L.one_sub_γ_pos.ne']; ring
    have hbell := bellmanOptOpEReal_lqrQuadFun L hP_pd.posSemidef q s
    rw [coe_lqrQuadFun, hbell, hdare, hq_eq]

private noncomputable def witnessL : LQRModel 2 2 where
  A := (1 / 2 : ℝ) • 1
  B := 0
  Q := 1
  hQ_psd := Matrix.PosDef.one.posSemidef
  R := 1
  hR_pd := Matrix.PosDef.one
  noise := symmDiracNoise (fun _ : Fin 2 ↦ 1)
  isProbabilityMeasure_noise := isProbabilityMeasure_symmDiracNoise _
  memLp_noise := memLp_symmDiracNoise _
  vecMean_noise := vecMean_symmDiracNoise _
  γ := 1 / 4
  γ_pos := by norm_num
  γ_lt_one := by norm_num

private noncomputable def witnessLhat : LQRModel 2 2 where
  A := (1 / 4 : ℝ) • 1
  B := 0
  Q := (2 : ℝ) • 1
  hQ_psd := (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  R := 1
  hR_pd := Matrix.PosDef.one
  noise := Measure.dirac 0
  isProbabilityMeasure_noise := Measure.dirac.isProbabilityMeasure
  memLp_noise _ := memLp_dirac eNorm_lt_top
  vecMean_noise := by
    ext i
    change ∫ w : Fin 2 → ℝ, w i ∂(Measure.dirac 0) = 0
    exact integral_dirac_zero (fun w ↦ w i)
      (continuous_apply i).measurable.stronglyMeasurable rfl
  γ := 1 / 4
  γ_pos := by norm_num
  γ_lt_one := by norm_num

private lemma witnessL_A : witnessL.A = (1 / 2 : ℝ) • 1 := rfl
private lemma witnessL_B : witnessL.B = 0 := rfl
private lemma witnessL_Q : witnessL.Q = (1 : ℝ) • 1 := one_smul ℝ 1 |>.symm
private lemma witnessL_γ : witnessL.γ = 1 / 4 := rfl
private lemma witnessLhat_A : witnessLhat.A = (1 / 4 : ℝ) • 1 := rfl
private lemma witnessLhat_B : witnessLhat.B = 0 := rfl
private lemma witnessLhat_Q : witnessLhat.Q = (2 : ℝ) • 1 := rfl
private lemma witnessLhat_γ : witnessLhat.γ = 1 / 4 := rfl

/-- Non-vacuity witness (`ns = 2`, `na = 2`): `AssmDPSolvable` and strict `AssmLQ` are jointly
inhabited on a genuinely mismatched 2D pair `(L, Lhat)` with `L.A ≠ Lhat.A`, `L.Q ≠ Lhat.Q`,
`L.noise ≠ Lhat.noise`, `P ≠ Phat`, and nonzero `lqrDStar` / `lqrDSigma`. -/
theorem exists_assmLQ_nontrivial :
    ∃ (L Lhat : LQRModel 2 2) (hDP : AssmDPSolvable (lqrMDP L) (lqrMDP Lhat) (lqrWeight 1))
      (P Phat : Matrix (Fin 2) (Fin 2) ℝ),
      AssmLQ L Lhat 1 one_pos hDP P Phat ∧ L.A ≠ Lhat.A ∧ P ≠ Phat := by
  have hrL : |√witnessL.γ * (1 / 2 : ℝ)| < 1 := by
    rw [witnessL_γ, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hrH : |√witnessLhat.γ * (1 / 4 : ℝ)| < 1 := by
    rw [witnessLhat_γ, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hDP1 := isDPSolvable_of_B_zero witnessL witnessL_B witnessL_A witnessL_Q one_pos hrL one_pos
  have hDP2 := isDPSolvable_of_B_zero witnessLhat witnessLhat_B witnessLhat_A witnessLhat_Q
    (by norm_num) hrH one_pos
  let hDP : AssmDPSolvable (lqrMDP witnessL) (lqrMDP witnessLhat) (lqrWeight 1) :=
    ⟨by rw [lqrMDP_γ, lqrMDP_γ, witnessL_γ, witnessLhat_γ], hDP1, hDP2⟩
  obtain ⟨-, hP_dare⟩ :=
    isStabilizingDARE_of_B_zero witnessL witnessL_B witnessL_A witnessL_Q one_pos hrL
  obtain ⟨-, hPhat_dare⟩ :=
    isStabilizingDARE_of_B_zero witnessLhat witnessLhat_B witnessLhat_A witnessLhat_Q
      (by norm_num) hrH
  let P : Matrix (Fin 2) (Fin 2) ℝ := ((1 - witnessL.γ * (1 / 2 : ℝ) ^ 2)⁻¹ * 1) • 1
  let Phat : Matrix (Fin 2) (Fin 2) ℝ := ((1 - witnessLhat.γ * (1 / 4 : ℝ) ^ 2)⁻¹ * 2) • 1
  have hcov1 : (lqrNoiseCov witnessL).trace = 2 := by
    dsimp only [Matrix.trace, Matrix.diag]
    rw [lqrNoiseCov_eq_vecSecondMoment]
    change ∑ i : Fin 2, vecSecondMoment (symmDiracNoise (fun _ : Fin 2 ↦ 1)) id i i = 2
    simp only [vecSecondMoment_symmDiracNoise, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hcov2 : lqrNoiseCov witnessLhat = 0 := by
    ext i j
    rw [lqrNoiseCov_eq_vecSecondMoment, vecSecondMoment_apply, Matrix.zero_apply]
    change ∫ w : Fin 2 → ℝ, w i * w j ∂(Measure.dirac 0) = 0
    exact integral_dirac_zero (fun w ↦ w i * w j)
      ((continuous_apply i).mul (continuous_apply j)).measurable.stronglyMeasurable (by simp)
  have hb_sigma : lqrBSigma witnessL witnessLhat 1 < 1 / witnessL.γ := by
    rw [lqrBSigma_def, hcov1, hcov2, Matrix.trace_zero, witnessL_γ]
    norm_num
  have hgain1 : ∀ M, lqrGainMat witnessL M = 0 := fun M ↦ by
    rw [lqrGainMat_eq, witnessL_B, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero]
  have hgain2 : lqrGainMat witnessLhat Phat = 0 := by
    rw [lqrGainMat_eq, witnessLhat_B, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero]
  have hop1 : witnessL.A.singularValue 0 ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [witnessL_A]; exact singularValue_zero_smul_one_sq _
  have hop2 : witnessLhat.A.singularValue 0 ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [witnessLhat_A]; exact singularValue_zero_smul_one_sq _
  have hb_op : lqrBSigmaOp witnessL witnessLhat (lqrGainMat witnessL P)
      (lqrGainMat witnessLhat Phat) (lqrGainMat witnessL Phat) < 1 / witnessL.γ := by
    simp only [lqrBSigmaOp_def, hgain1, hgain2, Matrix.mul_zero, sub_zero, hop1, hop2,
      witnessL_γ]
    norm_num
  have horig_eq : hDP.origOptVal = lqrQuadFun P
      (witnessL.γ * (lqrNoiseCov witnessL * P).trace / (1 - witnessL.γ)) 1 one_pos
      (Matrix.isStabilizingDARE_iff.mp hP_dare).1.isHermitian.isSymm := by
    rw [AssmDPSolvable.origOptVal_def]
    exact optValueFun_eq_lqrQuadFun_of_scalar witnessL witnessL_A witnessL_Q zero_le_one hrL
      hP_dare one_pos hDP1
  have hhat_eq : hDP.hatOptVal = lqrQuadFun Phat
      (witnessLhat.γ * (lqrNoiseCov witnessLhat * Phat).trace / (1 - witnessLhat.γ)) 1 one_pos
      (Matrix.isStabilizingDARE_iff.mp hPhat_dare).1.isHermitian.isSymm := by
    rw [AssmDPSolvable.hatOptVal_def]
    exact optValueFun_eq_lqrQuadFun_of_scalar witnessLhat witnessLhat_A witnessLhat_Q (by norm_num)
      hrH hPhat_dare one_pos hDP2
  refine ⟨witnessL, witnessLhat, hDP, P, Phat,
    ⟨hP_dare, hPhat_dare, horig_eq, hhat_eq, hb_sigma, hb_op⟩, ?_, ?_⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [witnessL_A, witnessLhat_A] at h00
    simp at h00
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [P, Phat, witnessL_γ, witnessLhat_γ, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h00
    norm_num at h00

end ModelInstabilityAndWitness

end Papers.arxiv_2402_08813

end
