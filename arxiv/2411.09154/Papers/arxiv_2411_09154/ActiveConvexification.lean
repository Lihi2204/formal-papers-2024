module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.SensingElimination
public import PaperLib.Optimization.Fractional.DinkelbachFractional

/-!
# Active Rate Convexification and Dinkelbach Fractional Transform

Formalization of slack-variable substitutions for RSMA common and private rate constraints,
first-order Taylor inner convex approximations, and Dinkelbach's fractional transform for the
radar sensing SINR objective from Section III-B of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.slackCommonNumCond`,
  `Papers.arxiv_2411_09154.slackCommonDenCond`,
  `Papers.arxiv_2411_09154.taylorCommonDenCond`,
  `Papers.arxiv_2411_09154.exists_slackCommon_iff`,
  `Papers.arxiv_2411_09154.slackCommonDenCond_of_taylorCommonDenCond`: common-stream slack
  substitution and sound first-order Taylor inner approximation.
- `Papers.arxiv_2411_09154.slackPrivateNumCond`,
  `Papers.arxiv_2411_09154.slackPrivateDenCond`,
  `Papers.arxiv_2411_09154.taylorPrivateDenCond`,
  `Papers.arxiv_2411_09154.exists_slackPrivate_iff`,
  `Papers.arxiv_2411_09154.slackPrivateDenCond_of_taylorPrivateDenCond`: private-stream slack
  substitution and sound first-order Taylor inner approximation.
- `Papers.arxiv_2411_09154.targetSensingMatrix`,
  `Papers.arxiv_2411_09154.clutterSensingMatrix`,
  `Papers.arxiv_2411_09154.sensingSinrCov_eq_trace_div`,
  `Papers.arxiv_2411_09154.dinkelbachObj`,
  `Papers.arxiv_2411_09154.isMaxOn_sensingSinrCov_iff_dinkelbachObj_nonneg`: Dinkelbach
  fractional programming reformulation of sensing SINR maximization.

## Source correspondence

- Slack substitutions and first-order Taylor approximations `(11)`–`(17)`
  (`\label{rate_k_tr}`, `\label{rate_k_fenzi}`–`\label{rate_fenmu_private}`,
  `TCCN-double_column.tex:861-934`): `slackCommonNumCond`, `slackCommonDenCond`,
  `taylorCommonDenCond`, `slackPrivateNumCond`, `slackPrivateDenCond`, `taylorPrivateDenCond`.
- Dinkelbach transform `(18)`–`(21)` (`\label{At_sense_initial}`–`\label{frac_objective}`,
  `TCCN-double_column.tex:946-987`): `targetSensingMatrix`, `clutterSensingMatrix`,
  `sensingSinrCov_eq_trace_div`, `dinkelbachObj`.

## Source notes

None in the convexified rate and Dinkelbach formulas `(11)`–`(21)` once $\mathbf{W}_0 = 0$.
-/

public section

namespace Papers.arxiv_2411_09154

open PaperLib
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### 1. Slack Variable Substitutions and First-Order Taylor Approximations -/

section SlackAndTaylor

/-- Common-stream numerator slack condition:
$2^{a_k} \le \rho_k (T_c + T_{\mathrm{p}}) + 1$. -/
def slackCommonNumCond (ρk Tc Tp ak : ℝ) : Prop :=
  (2 : ℝ) ^ ak ≤ ρk * (Tc + Tp) + 1

lemma slackCommonNumCond_def (ρk Tc Tp ak : ℝ) :
    slackCommonNumCond ρk Tc Tp ak = ((2 : ℝ) ^ ak ≤ ρk * (Tc + Tp) + 1) := by
  rfl

@[simp, grind =] lemma slackCommonNumCond_iff {ρk Tc Tp ak : ℝ} :
    slackCommonNumCond ρk Tc Tp ak ↔ (2 : ℝ) ^ ak ≤ ρk * (Tc + Tp) + 1 := by
  rfl

/-- Common-stream denominator slack condition:
$\rho_k T_{\mathrm{p}} + 1 \le 2^{a_k - \sum_{j=1}^K c_j}$. -/
def slackCommonDenCond (ρk Tp sumC ak : ℝ) : Prop :=
  ρk * Tp + 1 ≤ (2 : ℝ) ^ (ak - sumC)

lemma slackCommonDenCond_def (ρk Tp sumC ak : ℝ) :
    slackCommonDenCond ρk Tp sumC ak = (ρk * Tp + 1 ≤ (2 : ℝ) ^ (ak - sumC)) := by
  rfl

@[simp, grind =] lemma slackCommonDenCond_iff {ρk Tp sumC ak : ℝ} :
    slackCommonDenCond ρk Tp sumC ak ↔ ρk * Tp + 1 ≤ (2 : ℝ) ^ (ak - sumC) := by
  rfl

/-- First-order Taylor inner approximation of the common-stream denominator slack condition around
`(ak0, sumC0)`. -/
def taylorCommonDenCond (ρk Tp sumC ak ak0 sumC0 : ℝ) : Prop :=
  let e := (2 : ℝ) ^ (ak0 - sumC0)
  ρk * Tp + 1 ≤ e + Real.log 2 * e * (ak - ak0) - Real.log 2 * e * (sumC - sumC0)

lemma taylorCommonDenCond_def (ρk Tp sumC ak ak0 sumC0 : ℝ) :
    taylorCommonDenCond ρk Tp sumC ak ak0 sumC0 =
      (let e := (2 : ℝ) ^ (ak0 - sumC0)
      ρk * Tp + 1 ≤ e + Real.log 2 * e * (ak - ak0) - Real.log 2 * e * (sumC - sumC0)) := by
  rfl

@[simp, grind =] lemma taylorCommonDenCond_iff {ρk Tp sumC ak ak0 sumC0 : ℝ} :
    taylorCommonDenCond ρk Tp sumC ak ak0 sumC0 ↔
      let e := (2 : ℝ) ^ (ak0 - sumC0)
      ρk * Tp + 1 ≤ e + Real.log 2 * e * (ak - ak0) - Real.log 2 * e * (sumC - sumC0) := by
  rfl

/-- Private-stream numerator slack condition:
$2^{b_k} \le \rho_k (T_{\mathrm{p},k} + T_{\mathrm{p},-k}) + 1$. -/
def slackPrivateNumCond (ρk Tpk TpNotk bk : ℝ) : Prop :=
  (2 : ℝ) ^ bk ≤ ρk * (Tpk + TpNotk) + 1

lemma slackPrivateNumCond_def (ρk Tpk TpNotk bk : ℝ) :
    slackPrivateNumCond ρk Tpk TpNotk bk = ((2 : ℝ) ^ bk ≤ ρk * (Tpk + TpNotk) + 1) := by
  rfl

@[simp, grind =] lemma slackPrivateNumCond_iff {ρk Tpk TpNotk bk : ℝ} :
    slackPrivateNumCond ρk Tpk TpNotk bk ↔ (2 : ℝ) ^ bk ≤ ρk * (Tpk + TpNotk) + 1 := by
  rfl

/-- Private-stream denominator slack condition:
$\rho_k T_{\mathrm{p},-k} + 1 \le 2^{b_k + c_k - R_k^{\mathrm{th}}}$. -/
def slackPrivateDenCond (ρk TpNotk rTh ck bk : ℝ) : Prop :=
  ρk * TpNotk + 1 ≤ (2 : ℝ) ^ (bk + ck - rTh)

lemma slackPrivateDenCond_def (ρk TpNotk rTh ck bk : ℝ) :
    slackPrivateDenCond ρk TpNotk rTh ck bk =
      (ρk * TpNotk + 1 ≤ (2 : ℝ) ^ (bk + ck - rTh)) := by
  rfl

@[simp, grind =] lemma slackPrivateDenCond_iff {ρk TpNotk rTh ck bk : ℝ} :
    slackPrivateDenCond ρk TpNotk rTh ck bk ↔
      ρk * TpNotk + 1 ≤ (2 : ℝ) ^ (bk + ck - rTh) := by
  rfl

/-- First-order Taylor inner approximation of the private-stream denominator slack condition around
`(bk0, ck0)`. -/
def taylorPrivateDenCond (ρk TpNotk rTh ck bk bk0 ck0 : ℝ) : Prop :=
  let e := (2 : ℝ) ^ (bk0 + ck0 - rTh)
  ρk * TpNotk + 1 ≤ e + Real.log 2 * e * (bk + ck - bk0 - ck0)

lemma taylorPrivateDenCond_def (ρk TpNotk rTh ck bk bk0 ck0 : ℝ) :
    taylorPrivateDenCond ρk TpNotk rTh ck bk bk0 ck0 =
      (let e := (2 : ℝ) ^ (bk0 + ck0 - rTh)
      ρk * TpNotk + 1 ≤ e + Real.log 2 * e * (bk + ck - bk0 - ck0)) := by
  rfl

@[simp, grind =] lemma taylorPrivateDenCond_iff {ρk TpNotk rTh ck bk bk0 ck0 : ℝ} :
    taylorPrivateDenCond ρk TpNotk rTh ck bk bk0 ck0 ↔
      let e := (2 : ℝ) ^ (bk0 + ck0 - rTh)
      ρk * TpNotk + 1 ≤ e + Real.log 2 * e * (bk + ck - bk0 - ck0) := by
  rfl

private lemma rpow_two_taylor_le (x x0 : ℝ) :
    (2 : ℝ) ^ x0 + Real.log 2 * (2 : ℝ) ^ x0 * (x - x0) ≤ (2 : ℝ) ^ x := by
  linarith [Optimization.Dinkelbach.two_rpow_tangent_le x x0]

private lemma logb_two_ratio_iff_exists_slack {σSq A B L : ℝ} (hσ : 0 < σSq)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    L ≤ Real.logb 2 (1 + A / (B + σSq)) ↔
      ∃ t : ℝ, (2 : ℝ) ^ t ≤ (1 / σSq) * (A + B) + 1 ∧
        (1 / σSq) * B + 1 ≤ (2 : ℝ) ^ (t - L) := by
  have hden_pos : 0 < (1 / σSq) * B + 1 := by positivity
  have hnum_pos : 0 < (1 / σSq) * (A + B) + 1 := by positivity
  have hratio : 1 + A / (B + σSq) =
      ((1 / σSq) * (A + B) + 1) / ((1 / σSq) * B + 1) := by
    field_simp [hσ.ne']
    ring
  rw [hratio, Real.logb_div hnum_pos.ne' hden_pos.ne']
  constructor
  · intro hL
    refine ⟨Real.logb 2 ((1 / σSq) * (A + B) + 1), ?_, ?_⟩
    · rw [Real.rpow_logb (by norm_num) (by norm_num) hnum_pos]
    · have hle : Real.logb 2 ((1 / σSq) * B + 1) ≤
          Real.logb 2 ((1 / σSq) * (A + B) + 1) - L := by linarith
      calc (1 / σSq) * B + 1
          = (2 : ℝ) ^ Real.logb 2 ((1 / σSq) * B + 1) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hden_pos).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 ((1 / σSq) * (A + B) + 1) - L) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  · rintro ⟨t, ht1, ht2⟩
    have ht_le : t ≤ Real.logb 2 ((1 / σSq) * (A + B) + 1) := by
      rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := t)]
      exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) t) ht1
    have hsub_ge : Real.logb 2 ((1 / σSq) * B + 1) ≤ t - L := by
      rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := t - L)]
      exact Real.logb_le_logb_of_le (by norm_num) hden_pos ht2
    linarith

/-- Exact equivalence between the common-stream rate constraint and existence of slack variable
`ak`. -/
theorem exists_slackCommon_iff {σSq Tc Tp sumC : ℝ} (hσ : 0 < σSq) (hTc : 0 ≤ Tc) (hTp : 0 ≤ Tp) :
    sumC ≤ Real.logb 2 (1 + Tc / (Tp + σSq)) ↔
      ∃ ak : ℝ, slackCommonNumCond (1 / σSq) Tc Tp ak ∧
        slackCommonDenCond (1 / σSq) Tp sumC ak := by
  simpa [slackCommonNumCond_iff, slackCommonDenCond_iff] using
    logb_two_ratio_iff_exists_slack hσ hTc hTp

/-- Exact equivalence between the private-stream rate constraint and existence of slack variable
`bk`. -/
theorem exists_slackPrivate_iff {σSq Tpk TpNotk rTh ck : ℝ} (hσ : 0 < σSq)
    (hTpk : 0 ≤ Tpk) (hTpNotk : 0 ≤ TpNotk) :
    rTh ≤ ck + Real.logb 2 (1 + Tpk / (TpNotk + σSq)) ↔
      ∃ bk : ℝ, slackPrivateNumCond (1 / σSq) Tpk TpNotk bk ∧
        slackPrivateDenCond (1 / σSq) TpNotk rTh ck bk := by
  rw [show rTh ≤ ck + Real.logb 2 (1 + Tpk / (TpNotk + σSq)) ↔
      rTh - ck ≤ Real.logb 2 (1 + Tpk / (TpNotk + σSq)) by constructor <;> intro h <;> linarith]
  have hiff := logb_two_ratio_iff_exists_slack (L := rTh - ck) hσ hTpk hTpNotk
  simpa [slackPrivateNumCond_iff, slackPrivateDenCond_iff, sub_sub_eq_add_sub, add_comm] using hiff

/-- First-order Taylor inner approximation implies the exact common-stream denominator slack
constraint at all points. -/
theorem slackCommonDenCond_of_taylorCommonDenCond {ρk Tp sumC ak ak0 sumC0 : ℝ}
    (h : taylorCommonDenCond ρk Tp sumC ak ak0 sumC0) :
    slackCommonDenCond ρk Tp sumC ak := by
  rw [taylorCommonDenCond_iff] at h
  rw [slackCommonDenCond_iff]
  have htay := rpow_two_taylor_le (ak - sumC) (ak0 - sumC0)
  have halg : (2 : ℝ) ^ (ak0 - sumC0) +
      Real.log 2 * (2 : ℝ) ^ (ak0 - sumC0) * (ak - ak0) -
      Real.log 2 * (2 : ℝ) ^ (ak0 - sumC0) * (sumC - sumC0) =
      (2 : ℝ) ^ (ak0 - sumC0) +
        Real.log 2 * (2 : ℝ) ^ (ak0 - sumC0) * ((ak - sumC) - (ak0 - sumC0)) := by
    ring
  linarith

/-- At the expansion point `(ak0, sumC0)`, `taylorCommonDenCond` reduces identically to
`slackCommonDenCond`. -/
theorem taylorCommonDenCond_self (ρk Tp sumC0 ak0 : ℝ) :
    taylorCommonDenCond ρk Tp sumC0 ak0 ak0 sumC0 ↔ slackCommonDenCond ρk Tp sumC0 ak0 := by
  simp [taylorCommonDenCond_iff, slackCommonDenCond_iff]

/-- First-order Taylor inner approximation implies the exact private-stream denominator slack
constraint at all points. -/
theorem slackPrivateDenCond_of_taylorPrivateDenCond {ρk TpNotk rTh ck bk bk0 ck0 : ℝ}
    (h : taylorPrivateDenCond ρk TpNotk rTh ck bk bk0 ck0) :
    slackPrivateDenCond ρk TpNotk rTh ck bk := by
  rw [taylorPrivateDenCond_iff] at h
  rw [slackPrivateDenCond_iff]
  have htay := rpow_two_taylor_le (bk + ck - rTh) (bk0 + ck0 - rTh)
  have halg : (2 : ℝ) ^ (bk0 + ck0 - rTh) +
      Real.log 2 * (2 : ℝ) ^ (bk0 + ck0 - rTh) * (bk + ck - bk0 - ck0) =
      (2 : ℝ) ^ (bk0 + ck0 - rTh) +
        Real.log 2 * (2 : ℝ) ^ (bk0 + ck0 - rTh) * ((bk + ck - rTh) - (bk0 + ck0 - rTh)) := by
    ring
  linarith

/-- At the expansion point `(bk0, ck0)`, `taylorPrivateDenCond` reduces identically to
`slackPrivateDenCond`. -/
theorem taylorPrivateDenCond_self (ρk TpNotk rTh ck0 bk0 : ℝ) :
    taylorPrivateDenCond ρk TpNotk rTh ck0 bk0 bk0 ck0 ↔
      slackPrivateDenCond ρk TpNotk rTh ck0 bk0 := by
  simp [taylorPrivateDenCond_iff, slackPrivateDenCond_iff]

end SlackAndTaylor

/-! ### 2. Dinkelbach Fractional Transform -/

section Dinkelbach

variable {N M K I : ℕ}

/-- Target sensing covariance matrix $\mathbf{A}_t$:
$\mathbf{A}_t = \frac{1}{\sigma_s^2} \mathbf{H}_t \mathbf{H}_t^H \mathbf{A}(\theta_0) \mathbf{Q}
\mathbf{A}(\theta_0)^H$, where $\mathbf{H}_t = \mathbf{h}_t \mathbf{h}_t^H$. -/
noncomputable def targetSensingMatrix (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let hT := effectiveTargetChannel net Φ
  let Ht := Matrix.vecMulVec hT (star hT)
  let A0 := targetResponse N net.beta0 net.theta0
  ((1 / net.sigmaSqr : ℝ) : ℂ) • (Ht * Ht * (A0 * Q * A0ᴴ))

lemma targetSensingMatrix_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    targetSensingMatrix net Φ Q =
      let hT := effectiveTargetChannel net Φ
      let Ht := Matrix.vecMulVec hT (star hT)
      let A0 := targetResponse N net.beta0 net.theta0
      ((1 / net.sigmaSqr : ℝ) : ℂ) • (Ht * Ht * (A0 * Q * A0ᴴ)) := by
  rfl

/-- Clutter scatterer covariance matrix $\mathbf{B}_t$:
$\mathbf{B}_t = \sum_{i=1}^I \frac{1}{\sigma_s^2} \mathbf{H}_i \mathbf{H}_i^H \mathbf{A}(\theta_i)
\mathbf{Q} \mathbf{A}(\theta_i)^H$, where $\mathbf{H}_i = \mathbf{h}_i \mathbf{h}_i^H$. -/
noncomputable def clutterSensingMatrix (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin I,
    let hI := effectiveScatterChannel net Φ i
    let Hi := Matrix.vecMulVec hI (star hI)
    let Ai := targetResponse N (net.betaI i) (net.thetaI i)
    ((1 / net.sigmaSqr : ℝ) : ℂ) • (Hi * Hi * (Ai * Q * Aiᴴ))

lemma clutterSensingMatrix_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    clutterSensingMatrix net Φ Q =
      ∑ i : Fin I,
        let hI := effectiveScatterChannel net Φ i
        let Hi := Matrix.vecMulVec hI (star hI)
        let Ai := targetResponse N (net.betaI i) (net.thetaI i)
        ((1 / net.sigmaSqr : ℝ) : ℂ) • (Hi * Hi * (Ai * Q * Aiᴴ)) := by
  rfl

private lemma trace_smul_re (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (((r : ℂ) • M).trace).re = r * (M.trace).re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma vecMulVec_mul_self_star (h : Fin N → ℂ) :
    Matrix.vecMulVec h (star h) * Matrix.vecMulVec h (star h) =
      ((∑ n : Fin N, Complex.normSq (h n) : ℝ) : ℂ) • Matrix.vecMulVec h (star h) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : star (h k) * h k = (Complex.normSq (h k) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
  calc h i * star (h k) * (h k * star (h j))
      = (star (h k) * h k) * (h i * star (h j)) := by ring
    _ = (Complex.normSq (h k) : ℂ) * (h i * star (h j)) := by rw [hk]

private lemma trace_sensingTerm_re (σSqr : ℝ) (h : Fin N → ℂ) (A Q : Matrix (Fin N) (Fin N) ℂ) :
    ((((1 / σSqr : ℝ) : ℂ) •
      (Matrix.vecMulVec h (star h) * Matrix.vecMulVec h (star h) * (A * Q * Aᴴ))).trace).re =
      (1 / σSqr) * ((∑ n : Fin N, Complex.normSq (h n)) *
        ((Matrix.vecMulVec h (star h) * (A * Q * Aᴴ)).trace).re) := by
  rw [vecMulVec_mul_self_star, smul_mul_assoc, trace_smul_re, trace_smul_re, mul_assoc]

/-- Fractional trace identity:
$\gamma_{\mathrm{bs}} = \frac{\mathrm{Tr}(\mathbf{A}_t)}{\mathrm{Tr}(\mathbf{B}_t + \mathbf{I}_N)}$
whenever $\sigma_s^2 \neq 0$. -/
theorem sensingSinrCov_eq_trace_div (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) (hσ : net.sigmaSqr ≠ 0) :
    sensingSinrCov net Φ Q =
      ((targetSensingMatrix net Φ Q).trace).re /
        ((clutterSensingMatrix net Φ Q + 1).trace).re := by
  rw [sensingSinrCov_def, targetSensingMatrix_def, clutterSensingMatrix_def]
  dsimp only
  have hAt := trace_sensingTerm_re net.sigmaSqr (effectiveTargetChannel net Φ)
    (targetResponse N net.beta0 net.theta0) Q
  have hBt :
      (((∑ i : Fin I,
          let hI := effectiveScatterChannel net Φ i
          let Hi := Matrix.vecMulVec hI (star hI)
          let Ai := targetResponse N (net.betaI i) (net.thetaI i)
          ((1 / net.sigmaSqr : ℝ) : ℂ) • (Hi * Hi * (Ai * Q * Aiᴴ))) +
        (1 : Matrix (Fin N) (Fin N) ℂ)).trace).re =
      (1 / net.sigmaSqr) * ((∑ i : Fin I,
        let hI := effectiveScatterChannel net Φ i
        let Ai := targetResponse N (net.betaI i) (net.thetaI i)
        (Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
          ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)) +
        (net.sigmaSqr : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ).trace).re := by
    have hsum_eq :
        ((∑ i : Fin I,
          let hI := effectiveScatterChannel net Φ i
          let Hi := Matrix.vecMulVec hI (star hI)
          let Ai := targetResponse N (net.betaI i) (net.thetaI i)
          ((1 / net.sigmaSqr : ℝ) : ℂ) • (Hi * Hi * (Ai * Q * Aiᴴ))).trace).re =
        (1 / net.sigmaSqr) * (∑ i : Fin I,
          let hI := effectiveScatterChannel net Φ i
          let Ai := targetResponse N (net.betaI i) (net.thetaI i)
          ((Matrix.vecMulVec hI (star hI) * (Ai * Q * Aiᴴ)).trace *
            ((∑ n : Fin N, Complex.normSq (hI n) : ℝ) : ℂ)).re) := by
      rw [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [trace_sensingTerm_re]
      congr 1
      rw [Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_comm]
      ring
    rw [Matrix.trace_add, Complex.add_re, hsum_eq]
    simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Matrix.trace_one, Complex.natCast_re, Complex.natCast_im,
      Fintype.card_fin]
    field_simp [hσ]
  rw [hAt, hBt, mul_div_mul_left _ _ (one_div_ne_zero hσ)]

/-- Dinkelbach objective for sensing SINR maximization:
$f_{\mathrm{Dink}}(\omega, \mathbf{Q}) =
\omega \mathrm{Tr}(\mathbf{B}_t + \mathbf{I}_N)_{\mathrm{re}} -
\mathrm{Tr}(\mathbf{A}_t)_{\mathrm{re}}$. -/
noncomputable def dinkelbachObj (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (ω : ℝ) (Q : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ω * ((clutterSensingMatrix net Φ Q + 1).trace).re - ((targetSensingMatrix net Φ Q).trace).re

lemma dinkelbachObj_def (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (ω : ℝ) (Q : Matrix (Fin N) (Fin N) ℂ) :
    dinkelbachObj net Φ ω Q =
      ω * ((clutterSensingMatrix net Φ Q + 1).trace).re -
        ((targetSensingMatrix net Φ Q).trace).re := by
  rfl

/-- `dinkelbachObj net Φ ω Q` equals `-Optimization.Dinkelbach.dinkelbachGap` for the
target sensing numerator and clutter-plus-noise trace denominator. -/
theorem dinkelbachObj_eq_neg_dinkelbachGap (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (ω : ℝ) (Q : Matrix (Fin N) (Fin N) ℂ) :
    dinkelbachObj net Φ ω Q =
      -Optimization.Dinkelbach.dinkelbachGap
        (fun Q' ↦ ((targetSensingMatrix net Φ Q').trace).re)
        (fun Q' ↦ ((clutterSensingMatrix net Φ Q' + 1).trace).re) ω Q := by
  rw [dinkelbachObj_def, Optimization.Dinkelbach.dinkelbachGap_apply]
  ring

private lemma clutter_add_one_trace_pos (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) (hN : 0 < N) (hσ : 0 < net.sigmaSqr) :
    0 < ((clutterSensingMatrix net Φ Q + 1).trace).re := by
  rw [clutterSensingMatrix_def, Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum]
  have hsum : 0 ≤ ∑ i : Fin I,
      ((((1 / net.sigmaSqr : ℝ) : ℂ) •
        (Matrix.vecMulVec (effectiveScatterChannel net Φ i)
          (star (effectiveScatterChannel net Φ i)) *
          Matrix.vecMulVec (effectiveScatterChannel net Φ i)
            (star (effectiveScatterChannel net Φ i)) *
          (targetResponse N (net.betaI i) (net.thetaI i) * Q *
            (targetResponse N (net.betaI i) (net.thetaI i))ᴴ))).trace).re := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [trace_sensingTerm_re]
    exact mul_nonneg (one_div_nonneg.mpr hσ.le)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
        (trace_vecMulVec_mul_conj_nonneg hQ _ _).2)
  have h1 : ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re = (N : ℝ) := by simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  linarith

/-- At $\omega = \gamma_{\mathrm{bs}}(\mathbf{Q})$, the Dinkelbach objective vanishes
identically. -/
theorem dinkelbachObj_self (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) (hN : 0 < N) (hσ : 0 < net.sigmaSqr) :
    dinkelbachObj net Φ (sensingSinrCov net Φ Q) Q = 0 := by
  rw [dinkelbachObj_def, sensingSinrCov_eq_trace_div net Φ Q hσ.ne',
    div_mul_cancel₀ _ (clutter_add_one_trace_pos net Φ hQ hN hσ).ne', sub_self]

/-- Nonpositivity of `dinkelbachObj net Φ ω Q` implies
$\omega \le \gamma_{\mathrm{bs}}(\mathbf{Q})$. -/
theorem sensingSinrCov_ge_of_dinkelbachObj_nonpos (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) {ω : ℝ} {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (hN : 0 < N) (hσ : 0 < net.sigmaSqr)
    (hd : dinkelbachObj net Φ ω Q ≤ 0) :
    ω ≤ sensingSinrCov net Φ Q := by
  rw [dinkelbachObj_def] at hd
  rw [sensingSinrCov_eq_trace_div net Φ Q hσ.ne',
    le_div_iff₀ (clutter_add_one_trace_pos net Φ hQ hN hσ)]
  linarith

/-- Dinkelbach global optimality characterization: $\mathbf{Q}^*$ maximizes
$\gamma_{\mathrm{bs}}$ over a set $S$ of positive semidefinite matrices if and only if
$0 \le \omega^* \mathrm{Tr}(\mathbf{B}_t(\mathbf{Q}) + \mathbf{I}_N)_{\mathrm{re}} -
\mathrm{Tr}(\mathbf{A}_t(\mathbf{Q}))_{\mathrm{re}}$ for all $\mathbf{Q} \in S$. -/
theorem isMaxOn_sensingSinrCov_iff_dinkelbachObj_nonneg (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (S : Set (Matrix (Fin N) (Fin N) ℂ))
    (hS : ∀ Q ∈ S, Q.PosSemidef) (hN : 0 < N) (hσ : 0 < net.sigmaSqr)
    (QStar : Matrix (Fin N) (Fin N) ℂ) :
    IsMaxOn (sensingSinrCov net Φ) S QStar ↔
      ∀ Q ∈ S, 0 ≤ dinkelbachObj net Φ (sensingSinrCov net Φ QStar) Q := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, dinkelbachObj_def]
  refine forall₂_congr fun Q hQ ↦ ?_
  rw [sensingSinrCov_eq_trace_div net Φ Q hσ.ne',
    div_le_iff₀ (clutter_add_one_trace_pos net Φ (hS Q hQ) hN hσ)]
  constructor <;> intro h <;> linarith

end Dinkelbach

end Papers.arxiv_2411_09154
