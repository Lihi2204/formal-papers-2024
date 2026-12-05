module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v1), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.ReceiveBeamforming
public import Papers.arxiv_2412_19470.SCASurrogate

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Genuine-Carrier Counterexamples for Verified Source Discrepancies

This module constructs explicit, feasible uniform spherical-wave (USW) near-field ISAC
realizations proving the three mathematical discrepancies in `arXiv:2412.19470v1` (*Movable
Antenna-Aided Near-Field Integrated Sensing and Communication*) under standard Lean axioms:

1. **Erratum 1** (`MA_ISAC.tex:173-180`, `\label{receive_beam1}`--`\label{receive_beam2}`):
   when $p_0 = 0$ or $\mathbf{g}_0 = \mathbf{0}$ (via waveform cancellation
   $\mathbf{w}_0 + \mathbf{s}_0 = \mathbf{0}$ with nonzero covariance $\mathbf{R}$), both
   `paperOptSensingBeamformer` and `paperOptUlBeamformer` evaluate to $\mathbf{0}$ (violating
   C1/C2 unit norm), whereas `uswOptSensingBeamformer` and `totalOptUlBeamformer` retain unit norm
   and global SINR optimality; furthermore `paperSensingSteeringVec` depends on the unoptimized
   waveform realization $\mathbf{s}$ rather than $\mathbf{S}$ alone.
2. **Erratum 2** (`MA_ISAC.tex:204-218`, `\label{alpha_1}`--`\label{beta_3}`):
   for a feasible USW ISAC instance with $0 < \rho_{\mathrm{SI}} < 1$, the incoherent DC objective
   `tildeWSR` strictly differs from `weightedSumRateMat`, whereas `coherentTildeWSR` matches
   `weightedSumRateMat` identically.
3. **Erratum 3** (`MA_ISAC.tex:262`): for a feasible $K = 2$ USW instance
   with distinct positive downlink noise variances $\sigma_0^2 \ne \sigma_1^2$, the printed
   gradient `printedGradBeta3W` differs from the exact gradient `gradBeta3W`, and the resulting
   linearization `printedHatBeta3` fails the Taylor overestimate bound
   $\beta_3 \le \widehat{\beta}_3$ (and `printedHatWSR` fails the SCA lower-bound property).

## Main declarations

- `Papers.arxiv_2412_19470.erratum_receiveBeamforming_zero_norm`
- `Papers.arxiv_2412_19470.erratum_paperSensingSteeringVec_realization_dependent`
- `Papers.arxiv_2412_19470.erratum_tildeWSR_ne_weightedSumRateMat`
- `Papers.arxiv_2412_19470.erratum_printedGradBeta3W_ne_gradBeta3W`
- `Papers.arxiv_2412_19470.erratum_beta3_gt_printedHatBeta3`

## Source correspondence

- Erratum 1: Section III-A1, `MA_ISAC.tex:173-180`, Proposition 1.
- Erratum 2: Section III-A2, `MA_ISAC.tex:204-218`, equations (22), (23)--(28) (`\label{ccv_R}`,
  `\label{alpha_1}`--`\label{beta_3}`).
- Erratum 3: Section III-A2, `MA_ISAC.tex:262`, `\label{grad_23_end}`.
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace

noncomputable section

private lemma norm_sq_vec3 (x y z : ℝ) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [add_assoc]

private lemma norm_sq_sub_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ‖(WithLp.toLp 2 ![x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) -
        WithLp.toLp 2 ![x₂, y₂, z₂]‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [add_assoc]

private lemma inNearField_one_of_sq_lt {x y z : ℝ} (hsq : x ^ 2 + y ^ 2 + z ^ 2 < 4 ^ 2) :
    InNearField 1 1 (WithLp.toLp 2 ![x, y, z]) := by
  rw [inNearField_iff, rayleighDistance_def]
  have h4 : (4 : ℝ) * 1 ^ 2 / 1 = 4 := by norm_num
  rw [h4, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by positivity) hsq

private lemma norm_sub_vec3_eq_of_sq {x₁ y₁ z₁ x₂ y₂ z₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) -
        WithLp.toLp 2 ![x₂, y₂, z₂]‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sub_vec3, hsq, Real.sqrt_sq hr]

private lemma mvdrBeamformer_zero {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℂ) :
    mvdrBeamformer Q (0 : EuclideanSpace ℂ m) = 0 := by
  rw [mvdrBeamformer_def]
  have h0 : (WithLp.toLp 2 (Q⁻¹ *ᵥ (0 : EuclideanSpace ℂ m).ofLp) : EuclideanSpace ℂ m) = 0 := by
    ext i
    simp
  rw [h0, smul_zero]

private lemma twoElemTx_feasible :
    IsFeasiblePositionArray (planarSquareRegion (-1, 0) 1) (1 / 4)
      ![WithLp.toLp 2 ![(-1 : ℝ), 0, 0], WithLp.toLp 2 ![(-1 : ℝ), 1 / 4, 0]] := by
  rw [isFeasiblePositionArray_iff]
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · fin_cases a
    · simp [mem_planarSquareRegion_iff]
    · simp [mem_planarSquareRegion_iff]; norm_num
  · fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact (norm_sub_vec3_eq_of_sq (by norm_num) (by norm_num)).ge
    · exact (norm_sub_vec3_eq_of_sq (by norm_num) (by norm_num)).ge
    · exact (hab rfl).elim

private lemma twoElemRx_feasible :
    IsFeasiblePositionArray (planarSquareRegion (1, 0) 1) (1 / 4)
      ![WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![(1 : ℝ), 1 / 4, 0]] := by
  rw [isFeasiblePositionArray_iff]
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · fin_cases a
    · simp [mem_planarSquareRegion_iff]
    · simp [mem_planarSquareRegion_iff]; norm_num
  · fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact (norm_sub_vec3_eq_of_sq (by norm_num) (by norm_num)).ge
    · exact (norm_sub_vec3_eq_of_sq (by norm_num) (by norm_num)).ge
    · exact (hab rfl).elim

private lemma sphericalPhase_one_integer {p q : EuclideanSpace ℝ (Fin 3)} {n : ℤ}
    (hn : ‖p - q‖ = n) : sphericalPhase 1 p q = 1 := by
  rw [sphericalPhase_def, hn]
  have harg : Complex.I * (((2 * Real.pi / 1) * (n : ℝ) : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma sphericalPhase_one_half_integer {p q : EuclideanSpace ℝ (Fin 3)} {n : ℤ}
    (hn : ‖p - q‖ = (n : ℝ) + 1 / 2) : sphericalPhase 1 p q = -1 := by
  rw [sphericalPhase_def, hn]
  have harg : Complex.I * (((2 * Real.pi / 1) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) =
      (Real.pi * Complex.I) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma beta2Denom_eq' {N M K J L : ℕ}
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) (j : Fin J) :
    beta2Denom f G H_SI sigmaBS_sq b x j =
      (∑ l, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G l) (b j)).trace) +
        RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI (b j)).trace +
        (∑ i ∈ Finset.univ.erase j, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq := by
  rfl

private lemma coherentBeta2Denom_eq' {N M K J L : ℕ}
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x : SCAVars N K J L) (j : Fin J) :
    coherentBeta2Denom f G H_SI sigmaBS_sq b x j =
      RCLike.re
          (txCovarianceMat x.1 x.2.1 * pullOuterProd (totalEchoChannel G H_SI) (b j)).trace +
        (∑ i ∈ Finset.univ.erase j, x.2.2 i * ‖inner ℂ (b j) (f i)‖ ^ 2) + sigmaBS_sq := by
  rfl

private lemma beta3Denom_eq' {N K J L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x : SCAVars N K J L) (k : Fin K) :
    beta3Denom h sigmaD_sq x k =
      RCLike.re (((∑ l, x.1 l) + ∑ i ∈ Finset.univ.erase k, x.2.1 i) *
        outerProd (h k) (h k)).trace + sigmaD_sq k := by
  rfl

private lemma re_trace_real_smul_conjTranspose_neg_real_smul {n : Type*} [Fintype n]
    (a b : ℝ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    RCLike.re ((((a : ℝ) : ℂ) • A)ᴴ * -(((b : ℝ) : ℂ) • A)).trace =
      -(a * b * RCLike.re (A * A).trace) := by
  have hmat : (((a : ℝ) : ℂ) • A)ᴴ * -(((b : ℝ) : ℂ) • A) =
      -((a * b : ℝ) : ℂ) • (A * A) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hneg : (-((a * b : ℝ) : ℂ) • (A * A)).trace =
      -(((a * b : ℝ) : ℂ) * (A * A).trace) := by
    rw [neg_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  rw [hmat, hneg, RCLike.re_eq_complex_re, Complex.neg_re, Complex.re_ofReal_mul]

private lemma complex_mul_star_re (z : ℂ) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj', RCLike.re_eq_complex_re]
  norm_cast

private lemma complex_mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  simp [RCLike.star_def, Complex.mul_conj', hz]

/-! ### Erratum 1: Receive Beamforming Zero-Norm Degeneracy and Waveform Dependence -/

/-- Jointly feasible USW near-field ISAC realization with $N = M = 2$, $K = J = L = 1$,
$\lambda = 1$, $0 < \rho_{\mathrm{SI}} < 1$, distinct near-field users and target, simplex rate
weights, and nonzero transmit covariance $\mathbf{R} = \mathbf{S}_0 + \mathbf{w}_0 \mathbf{w}_0^H$
such that `p 0 = 0` and `w 0 + s 0 = 0` (with `S 0 = outerProd (s 0) (s 0)`), causing both
`paperOptSensingBeamformer` and `paperOptUlBeamformer` to vanish identically (violating C1 and
C2), while `uswOptSensingBeamformer` and `totalOptUlBeamformer` maintain unit norm and achieve
global SINR optimality. -/
theorem erratum_receiveBeamforming_zero_norm :
    let lam : ℝ := 1
    let A : ℝ := 1
    let D : ℝ := 1 / 4
    let P_D_max : ℝ := 1
    let P_U_max : ℝ := 1
    let sigmaBS_sq : ℝ := 1
    let C_t := planarSquareRegion (-1, 0) A
    let C_r := planarSquareRegion (1, 0) A
    let t : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0, 0], WithLp.toLp 2 ![(-1 : ℝ), 1 / 4, 0]]
    let r : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![(1 : ℝ), 1 / 4, 0]]
    let qD : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, 0, 2]
    let qU : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, 1, 2]
    let qS : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, -1, 2]
    let rhoSI : ℝ := 1 / 2
    let rhoU : Fin 1 → ℂ := fun _ => 1
    let rhoS : Fin 1 → ℂ := fun _ => 1
    let wS : Fin 1 → ℝ := fun _ => 1 / 3
    let wU : Fin 1 → ℝ := fun _ => 1 / 3
    let wD : Fin 1 → ℝ := fun _ => 1 / 3
    let f := fun j => ulChannel lam (rhoU j) (qU j) r
    let G := fun l => sensingChannel lam (rhoS l) (qS l) t r
    let H_SI := siChannel lam rhoSI t r
    let w : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      WithLp.toLp 2 ![1, 0]
    let s : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => -w 0
    let S : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun l => outerProd (s l) (s l)
    let p : Fin 1 → ℝ := fun _ => 0
    let R := txCovariance S w
    let uPaper := paperOptSensingBeamformer f G H_SI R p sigmaBS_sq w s
    let bPaper := paperOptUlBeamformer f G H_SI R p sigmaBS_sq
    let uOpt := uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq
    let bOpt := totalOptUlBeamformer f G H_SI R p sigmaBS_sq
    0 < rhoSI ∧ rhoSI < 1 ∧
    InNearField A lam (qD 0) ∧ InNearField A lam (qU 0) ∧ InNearField A lam (qS 0) ∧
    qD 0 ≠ qU 0 ∧ qD 0 ≠ qS 0 ∧ qU 0 ≠ qS 0 ∧
    IsSimplexWeightTriplet wS wU wD ∧
    IsFeasibleJoint C_t C_r D P_D_max P_U_max uOpt bOpt S w p t r ∧
    S 0 ≠ 0 ∧ R ≠ 0 ∧
    uPaper 0 = 0 ∧ ‖uPaper 0‖ ^ 2 ≠ 1 ∧
    bPaper 0 = 0 ∧ ‖bPaper 0‖ ^ 2 ≠ 1 ∧
    ‖uOpt 0‖ ^ 2 = 1 ∧ ‖bOpt 0‖ ^ 2 = 1 ∧
    (∀ u0 : EuclideanSpace ℂ (Fin 2), ‖u0‖ ^ 2 = 1 →
      sensingSINR f G H_SI R p sigmaBS_sq 0 u0 ≤
        sensingSINR f G H_SI R p sigmaBS_sq 0 (uOpt 0)) ∧
    (∀ b0 : EuclideanSpace ℂ (Fin 2), ‖b0‖ ^ 2 = 1 →
      ulSINR f G H_SI R p sigmaBS_sq 0 b0 ≤
        ulSINR f G H_SI R p sigmaBS_sq 0 (bOpt 0)) := by
  intro lam A D P_D_max P_U_max sigmaBS_sq C_t C_r t r qD qU qS rhoSI rhoU rhoS
    wS wU wD f G H_SI w s S p R uPaper bPaper uOpt bOpt
  have hS_psd : ∀ l, (S l).PosSemidef := fun l => posSemidef_outerProd_self (s l)
  have hR_psd : R.PosSemidef := posSemidef_txCovariance hS_psd w
  have hp_nn : ∀ j, 0 ≤ p j := fun _ => le_rfl
  have hsig_pos : 0 < sigmaBS_sq := by norm_num [sigmaBS_sq]
  have hu_unit : IsUnitNormFamily uOpt :=
    isUnitNormFamily_uswOptSensingBeamformer lam qS r f G H_SI hR_psd hp_nn hsig_pos
  have hb_unit : IsUnitNormFamily bOpt :=
    isUnitNormFamily_totalOptUlBeamformer f G H_SI hR_psd hp_nn hsig_pos
  have hw0_norm : ‖w 0‖ ^ 2 = 1 / 2 := by
    have he0 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    rw [show w 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (WithLp.toLp 2 ![1, 0]) from rfl,
      norm_smul, mul_pow, he0, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs0_norm : ‖s 0‖ ^ 2 = 1 / 2 := by simp [s, hw0_norm]
  have hDL : IsFeasibleDLBeamforming P_D_max S w := by
    rw [isFeasibleDLBeamforming_iff]
    refine ⟨hS_psd, ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have htr : RCLike.re (S 0).trace = 1 / 2 := by
      simp only [S, rclike_re_trace_outerProd_self]
      exact hs0_norm
    rw [htr, hw0_norm]
    norm_num [P_D_max]
  have hUL : IsFeasibleULPower P_U_max p := by
    rw [isFeasibleULPower_iff]
    intro j
    simp [p, P_U_max]
  have hJoint : IsFeasibleJoint C_t C_r D P_D_max P_U_max uOpt bOpt S w p t r :=
    (isFeasibleJoint_iff C_t C_r D P_D_max P_U_max uOpt bOpt S w p t r).mpr
      ⟨(isFeasibleInner_iff P_D_max P_U_max uOpt bOpt S w p).mpr ⟨hu_unit, hb_unit, hDL, hUL⟩,
        twoElemTx_feasible, twoElemRx_feasible⟩
  have hS0_ne : S 0 ≠ 0 := by
    intro h0
    have htr : RCLike.re (S 0).trace = 0 := by simp [h0]
    simp only [S, rclike_re_trace_outerProd_self, hs0_norm] at htr
    norm_num at htr
  have hR_ne : R ≠ 0 := by
    intro h0
    have htr : RCLike.re R.trace = 0 := by simp [h0]
    have hRtr : RCLike.re R.trace = 1 := by
      simp only [R, txCovariance_def, Fin.sum_univ_one, Matrix.trace_add, map_add,
        S, rclike_re_trace_outerProd_self]
      rw [hs0_norm, hw0_norm]
      norm_num
    linarith
  have huPaper0 : uPaper 0 = 0 := by
    have hsteer : paperSensingSteeringVec G w s 0 = 0 := by
      rw [paperSensingSteeringVec_def, Fin.sum_univ_one, Fin.sum_univ_one]
      have hsum : w 0 + s 0 = 0 := by simp [s]
      rw [hsum]
      ext i
      simp
    simp only [uPaper, paperOptSensingBeamformer_def, hsteer, mvdrBeamformer_zero]
  have hbPaper0 : bPaper 0 = 0 := by
    have hscaled : scaledUlChannel p f 0 = 0 := by
      simp [scaledUlChannel_def, p]
    simp only [bPaper, paperOptUlBeamformer_def, hscaled, mvdrBeamformer_zero]
  have hqDU : qD 0 ≠ qU 0 := by
    intro hq
    have h1 := congrArg (fun v => v.ofLp 1) hq
    dsimp [qD, qU] at h1
    norm_num at h1
  have hqDS : qD 0 ≠ qS 0 := by
    intro hq
    have h1 := congrArg (fun v => v.ofLp 1) hq
    dsimp [qD, qS] at h1
    norm_num at h1
  have hqUS : qU 0 ≠ qS 0 := by
    intro hq
    have h1 := congrArg (fun v => v.ofLp 1) hq
    dsimp [qU, qS] at h1
    norm_num at h1
  have hSimplex : IsSimplexWeightTriplet wS wU wD :=
    (isSimplexWeightTriplet_iff wS wU wD).mpr
      ⟨fun _ => by norm_num [wS], fun _ => by norm_num [wU], fun _ => by norm_num [wD],
        by simp [wS, wU, wD]; norm_num⟩
  refine ⟨by norm_num [rhoSI], by norm_num [rhoSI],
    show InNearField 1 1 (WithLp.toLp 2 ![0, 0, 2]) from inNearField_one_of_sq_lt (by norm_num),
    show InNearField 1 1 (WithLp.toLp 2 ![0, 1, 2]) from inNearField_one_of_sq_lt (by norm_num),
    show InNearField 1 1 (WithLp.toLp 2 ![0, -1, 2]) from inNearField_one_of_sq_lt (by norm_num),
    hqDU, hqDS, hqUS, hSimplex, hJoint, hS0_ne, hR_ne, huPaper0, ?_, hbPaper0, ?_,
    (isUnitNormFamily_iff uOpt).mp hu_unit 0,
    (isUnitNormFamily_iff bOpt).mp hb_unit 0,
    fun u0 hu0 =>
      uswOptSensingBeamformer_optimal lam 1 qS t r f H_SI hR_psd hp_nn hsig_pos rfl hu0,
    fun b0 hb0 => totalOptUlBeamformer_optimal f G H_SI hR_psd hp_nn hsig_pos 0 hb0⟩
  · rw [huPaper0, norm_zero, zero_pow two_ne_zero]
    norm_num
  · rw [hbPaper0, norm_zero, zero_pow two_ne_zero]
    norm_num

/-- For fixed sensing covariance $\mathbf{S}_0$ and downlink beamformer $\mathbf{w}_0 =
\mathbf{0}$ (hence fixed transmit covariance $\mathbf{R} = \mathbf{S}_0$), negating the waveform
realization $\mathbf{s}_0 \mapsto -\mathbf{s}_0$ preserves $\mathbf{S}_0 = \mathbf{s}_0
\mathbf{s}_0^H$ and $\mathbf{R}$, yet changes `paperSensingSteeringVec`
($\mathbf{g}_0 \mapsto -\mathbf{g}_0$ with $\mathbf{g}_0 \ne \mathbf{0}$), proving
`paperSensingSteeringVec` depends on the realization $\mathbf{s}_l$ rather than $\mathbf{S}_l$
alone. -/
theorem erratum_paperSensingSteeringVec_realization_dependent :
    let lam : ℝ := 1
    let t : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0, 0], WithLp.toLp 2 ![(-1 : ℝ), 1 / 4, 0]]
    let r : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![(1 : ℝ), 1 / 4, 0]]
    let qS : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, 0, 2]
    let rhoS : Fin 1 → ℂ := fun _ => 1
    let G := fun l => sensingChannel lam (rhoS l) (qS l) t r
    let w : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => 0
    let s₁ : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => WithLp.toLp 2 ![1, 0]
    let s₂ : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => -WithLp.toLp 2 ![1, 0]
    (∀ l, outerProd (s₁ l) (s₁ l) = outerProd (s₂ l) (s₂ l)) ∧
    txCovariance (fun l => outerProd (s₁ l) (s₁ l)) w =
      txCovariance (fun l => outerProd (s₂ l) (s₂ l)) w ∧
    paperSensingSteeringVec G w s₁ 0 ≠ 0 ∧
    paperSensingSteeringVec G w s₁ 0 ≠ paperSensingSteeringVec G w s₂ 0 := by
  intro lam t r qS rhoS G w s₁ s₂
  have hS_eq : ∀ l, outerProd (s₁ l) (s₁ l) = outerProd (s₂ l) (s₂ l) := by
    intro l
    ext i j
    simp [s₁, s₂]
  have hcov_eq : txCovariance (fun l => outerProd (s₁ l) (s₁ l)) w =
      txCovariance (fun l => outerProd (s₂ l) (s₂ l)) w := by
    simp only [txCovariance_def, Fin.sum_univ_one, hS_eq 0]
  have hsteer_neg : paperSensingSteeringVec G w s₂ 0 = -paperSensingSteeringVec G w s₁ 0 := by
    rw [paperSensingSteeringVec_def, paperSensingSteeringVec_def]
    ext i
    simp [w, s₁, s₂, Matrix.mulVec]
  have hsteer_ne : paperSensingSteeringVec G w s₁ 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v => ‖v.ofLp 0‖) h0
    simp only [PiLp.zero_apply, norm_zero] at h00
    have hval : (paperSensingSteeringVec G w s₁ 0).ofLp 0 =
        sphericalPhase lam (r 0) (qS 0) * star (sphericalPhase lam (t 0) (qS 0)) := by
      simp [paperSensingSteeringVec_def, G, sensingChannel_apply, rhoS, w, s₁, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    rw [hval, norm_mul, norm_star, norm_sphericalPhase, norm_sphericalPhase, mul_one] at h00
    norm_num at h00
  refine ⟨hS_eq, hcov_eq, hsteer_ne, fun heq => ?_⟩
  have h2 : (2 : ℂ) • paperSensingSteeringVec G w s₁ 0 = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [heq, hsteer_neg]
    exact add_neg_cancel _
  exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hsteer_ne) h2

/-! ### Erratum 2: Incoherent DC Objective Discrepancy (`tildeWSR` vs `weightedSumRateMat`) -/

/-- Jointly feasible USW near-field ISAC instance ($N = M = 2$, $K = J = L = 1$, $\lambda = 1$,
$\rho_{\mathrm{SI}} = 1 / 2 \in (0, 1)$, distinct near-field users and target, simplex weights,
unit-norm receive beamformers, and feasible PSD covariances and UL power) where the incoherent
objective `tildeWSR` strictly differs from `weightedSumRateMat`, whereas `coherentTildeWSR`
equals `weightedSumRateMat`.

Specifically, taking $t_0 = (-1, 0, 0)$, $r_0 = (1, 0, 0)$, $q_{\mathrm{S}_0} = (-1, 0, 3 / 2)$
gives $\|t_0 - r_0\| = 2$ (phase $+1$), $\|r_0 - q_{\mathrm{S}_0}\| = 5 / 2$ (phase $-1$), and
$\|t_0 - q_{\mathrm{S}_0}\| = 3 / 2$ (phase $-1$), so $\mathbf{G}_0(0, 0) = +1$ while
$\mathbf{H}_{\mathrm{SI}}(0, 0) = 1 / 2$; hence
$\mathbf{A} = \mathbf{G}_0 + \mathbf{H}_{\mathrm{SI}}$ has squared entry $(3 / 2)^2 = 9 / 4$
whereas the incoherent sum in `alpha2`/`beta2` omits the cross-term $2 \mathrm{Re}(\dots) = 1$
and yields $1 + 1 / 4 = 5 / 4$. -/
theorem erratum_tildeWSR_ne_weightedSumRateMat :
    let lam : ℝ := 1
    let A : ℝ := 1
    let D : ℝ := 1 / 4
    let P_D_max : ℝ := 1
    let P_U_max : ℝ := 1
    let sigmaBS_sq : ℝ := 1
    let sigmaD_sq : Fin 1 → ℝ := fun _ => 1
    let t : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0, 0], WithLp.toLp 2 ![(-1 : ℝ), 1 / 4, 0]]
    let r : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![(1 : ℝ), 1 / 4, 0]]
    let qD : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, 0, 2]
    let qU : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, 1, 2]
    let qS : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![-1, 0, 3 / 2]
    let rhoSI : ℝ := 1 / 2
    let rhoD : Fin 1 → ℂ := fun _ => 1
    let rhoU : Fin 1 → ℂ := fun _ => 1
    let rhoS : Fin 1 → ℂ := fun _ => 1
    let wS : Fin 1 → ℝ := fun _ => 0
    let wU : Fin 1 → ℝ := fun _ => 1
    let wD : Fin 1 → ℝ := fun _ => 0
    let f := fun j => ulChannel lam (rhoU j) (qU j) r
    let h := fun k => dlChannel lam (rhoD k) (qD k) t
    let G := fun l => sensingChannel lam (rhoS l) (qS l) t r
    let H_SI := siChannel lam rhoSI t r
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let u : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => e0
    let b : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => e0
    let S : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => outerProd e0 e0
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 0
    let p : Fin 1 → ℝ := fun _ => 1
    0 < rhoSI ∧ rhoSI < 1 ∧
    InNearField A lam (qD 0) ∧ InNearField A lam (qU 0) ∧ InNearField A lam (qS 0) ∧
    qD 0 ≠ qU 0 ∧ qD 0 ≠ qS 0 ∧ qU 0 ≠ qS 0 ∧
    IsFeasiblePositionArray (planarSquareRegion (-1, 0) A) D t ∧
    IsFeasiblePositionArray (planarSquareRegion (1, 0) A) D r ∧
    IsSimplexWeightTriplet wS wU wD ∧
    IsUnitNormFamily u ∧ IsUnitNormFamily b ∧
    IsFeasibleDLCovariance P_D_max S W ∧ IsFeasibleULPower P_U_max p ∧
    0 < sigmaBS_sq ∧ (∀ k, 0 < sigmaD_sq k) ∧
    tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b (S, W, p) ≠
      weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p ∧
    coherentTildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b (S, W, p) =
      weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p := by
  intro lam A D P_D_max P_U_max sigmaBS_sq sigmaD_sq t r qD qU qS rhoSI rhoD rhoU rhoS
    wS wU wD f h G H_SI e0 u b S W p
  have he0_norm : ‖e0‖ ^ 2 = 1 := by simp [e0]
  have hS_psd : ∀ l, (S l).PosSemidef := fun _ => posSemidef_outerProd_self e0
  have hW_psd : ∀ k, (W k).PosSemidef := fun _ => Matrix.PosSemidef.zero
  have hp_nn : ∀ j, 0 ≤ p j := fun _ => by norm_num [p]
  have hu_unit : IsUnitNormFamily u := (isUnitNormFamily_iff u).mpr fun _ => he0_norm
  have hb_unit : IsUnitNormFamily b := (isUnitNormFamily_iff b).mpr fun _ => he0_norm
  have hDL : IsFeasibleDLCovariance P_D_max S W := by
    rw [isFeasibleDLCovariance_iff]
    refine ⟨hS_psd, hW_psd, ?_⟩
    simp only [Fin.sum_univ_one, S, W, rclike_re_trace_outerProd_self, he0_norm,
      Matrix.trace_zero, map_zero, add_zero, P_D_max]
    norm_num
  have hUL : IsFeasibleULPower P_U_max p := by
    rw [isFeasibleULPower_iff]
    intro j
    simp [p, P_U_max]
  have hCoh : coherentTildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b (S, W, p) =
      weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p :=
    (weightedSumRateMat_eq_coherent_dc wS wU wD f h G H_SI hu_unit hb_unit hS_psd hW_psd hp_nn
      (by norm_num [sigmaBS_sq]) (fun k => by norm_num [sigmaD_sq])).symm
  have hd_tr : ‖t 0 - r 0‖ = ((2 : ℤ) : ℝ) :=
    norm_sub_vec3_eq_of_sq (by norm_num) (by norm_num)
  have hd_rq : ‖r 0 - qS 0‖ = ((2 : ℤ) : ℝ) + 1 / 2 :=
    norm_sub_vec3_eq_of_sq (by norm_num) (by norm_num)
  have hd_tq : ‖t 0 - qS 0‖ = ((1 : ℤ) : ℝ) + 1 / 2 :=
    norm_sub_vec3_eq_of_sq (by norm_num) (by norm_num)
  have hH00 : H_SI 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    simp only [H_SI, siChannel_apply, rhoSI, show lam = 1 from rfl,
      sphericalPhase_one_integer hd_tr, mul_one]
  have hG00 : G 0 0 0 = 1 := by
    simp only [G, sensingChannel_apply, rhoS, show lam = 1 from rfl,
      sphericalPhase_one_half_integer hd_rq, sphericalPhase_one_half_integer hd_tq]
    norm_num
  have hR_eq : txCovarianceMat S W = outerProd e0 e0 := by
    simp [txCovarianceMat_def, S, W]
  have he0_pull : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      RCLike.re (outerProd e0 e0 * pullOuterProd X e0).trace = ‖X 0 0‖ ^ 2 := by
    intro X
    rw [re_trace_mul_pullOuterProd, quadForm_def]
    have hmul : (X * outerProd e0 e0 * Xᴴ) *ᵥ e0.ofLp =
        fun i => X i 0 * star (X 0 0) := by
      ext i
      simp [e0, EuclideanSpace.single, Matrix.mul_apply, outerProd_apply, Matrix.mulVec,
        dotProduct]
    rw [hmul]
    have hdot : star e0.ofLp ⬝ᵥ (fun i => X i 0 * star (X 0 0)) = X 0 0 * star (X 0 0) := by
      simp [e0, EuclideanSpace.single, dotProduct, Fin.sum_univ_two]
    rw [hdot, complex_mul_star_re]
  have hf00 : ‖inner ℂ e0 (f 0)‖ ^ 2 = 1 := by
    have h1 : inner ℂ e0 (f 0) = (f 0).ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e0, EuclideanSpace.single]
    rw [h1]
    simp only [f, ulChannel_ofLp_apply, rhoU, one_mul, norm_sphericalPhase, one_pow]
  have htilde : tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b (S, W, p) =
      Real.logb 2 (13 / 4) - Real.logb 2 (9 / 4) := by
    rw [tildeWSR_def, alpha1_def, alpha2_def, alpha3_def, beta1_def, beta2_def, beta3_def]
    simp only [beta2Denom_eq', wS, wU, wD, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      sub_zero, Fin.sum_univ_one, hR_eq, b, he0_pull, hG00, hH00, hf00, p, sigmaBS_sq]
    norm_num
  have hcoh_val : coherentTildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b (S, W, p) =
      Real.logb 2 (17 / 4) - Real.logb 2 (13 / 4) := by
    rw [coherentTildeWSR_def, coherentAlpha1_def, coherentAlpha2_def, alpha3_def,
      coherentBeta1_def, coherentBeta2_def, beta3_def]
    simp only [coherentBeta2Denom_eq', wS, wU, wD, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero, sub_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hR_eq, b, he0_pull, totalEchoChannel_def, Matrix.add_apply, hH00, hG00, hf00, p, sigmaBS_sq,
      Finset.erase_singleton, Finset.sum_empty]
    norm_num
  have hne : tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b (S, W, p) ≠
      weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p := by
    rw [← hCoh, htilde, hcoh_val]
    have hlt : Real.logb 2 (17 / 4) - Real.logb 2 (13 / 4) <
        Real.logb 2 (13 / 4) - Real.logb 2 (9 / 4) := by
      rw [← Real.logb_div (by norm_num) (by norm_num),
        ← Real.logb_div (by norm_num) (by norm_num)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    exact hlt.ne'
  have hqDU : qD 0 ≠ qU 0 := by
    intro hq; have h1 := congrArg (fun v => v.ofLp 1) hq; dsimp [qD, qU] at h1; norm_num at h1
  have hqDS : qD 0 ≠ qS 0 := by
    intro hq; have h0 := congrArg (fun v => v.ofLp 0) hq; dsimp [qD, qS] at h0; norm_num at h0
  have hqUS : qU 0 ≠ qS 0 := by
    intro hq; have h0 := congrArg (fun v => v.ofLp 0) hq; dsimp [qU, qS] at h0; norm_num at h0
  have hSimplex : IsSimplexWeightTriplet wS wU wD :=
    (isSimplexWeightTriplet_iff wS wU wD).mpr
      ⟨fun _ => by norm_num [wS], fun _ => by norm_num [wU], fun _ => by norm_num [wD],
        by simp [wS, wU, wD]⟩
  exact ⟨by norm_num [rhoSI], by norm_num [rhoSI],
    show InNearField 1 1 (WithLp.toLp 2 ![0, 0, 2]) from inNearField_one_of_sq_lt (by norm_num),
    show InNearField 1 1 (WithLp.toLp 2 ![0, 1, 2]) from inNearField_one_of_sq_lt (by norm_num),
    show InNearField 1 1 (WithLp.toLp 2 ![-1, 0, 3 / 2]) from
      inNearField_one_of_sq_lt (by norm_num),
    hqDU, hqDS, hqUS,
    twoElemTx_feasible, twoElemRx_feasible,
    hSimplex, hu_unit, hb_unit, hDL, hUL,
    by norm_num [sigmaBS_sq], fun _ => by norm_num [sigmaD_sq], hne, hCoh⟩

/-! ### Erratum 3: Wrong Noise Variance Index in Printed $\nabla_{\mathbf{W}_k}\beta_3$ -/

/-- Feasible $K = 2$ USW instance with distinct positive downlink noise variances
`sigmaD_sq 0 = 1`, `sigmaD_sq 1 = 2`, positive weights `wD`, nonzero channels `h`, and
`x_c ∈ scaCone`, where `printedGradBeta3W` differs from the true gradient `gradBeta3W`. -/
theorem erratum_printedGradBeta3W_ne_gradBeta3W :
    let lam : ℝ := 1
    let t : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0, 0], WithLp.toLp 2 ![(-1 : ℝ), 1 / 4, 0]]
    let qD : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 2], WithLp.toLp 2 ![0, 1, 2]]
    let rhoD : Fin 2 → ℂ := fun _ => 1
    let h := fun k => dlChannel lam (rhoD k) (qD k) t
    let wD : Fin 2 → ℝ := fun _ => 1 / 2
    let sigmaD_sq : Fin 2 → ℝ := ![1, 2]
    let x_c : SCAVars 2 2 1 1 := (0, 0, 0)
    (∀ k, InNearField 1 lam (qD k)) ∧ qD 0 ≠ qD 1 ∧
    (∀ k, 0 < wD k) ∧ (∀ k, 0 < sigmaD_sq k) ∧
    (∀ k, h k ≠ 0) ∧ x_c ∈ scaCone 2 2 1 1 ∧
    printedGradBeta3W wD h sigmaD_sq x_c 0 ≠ gradBeta3W wD h sigmaD_sq x_c 0 := by
  intro lam t qD rhoD h wD sigmaD_sq x_c
  have hne_0 : h 0 ≠ 0 := by
    intro h0
    have := congrArg (fun v => ‖v.ofLp 0‖) h0
    simp [h, dlChannel_ofLp_apply, rhoD] at this
  have hne_1 : h 1 ≠ 0 := by
    intro h0
    have := congrArg (fun v => ‖v.ofLp 0‖) h0
    simp [h, dlChannel_ofLp_apply, rhoD] at this
  have hneq : printedGradBeta3W wD h sigmaD_sq x_c 0 ≠ gradBeta3W wD h sigmaD_sq x_c 0 := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) heq
    have hd1 : (h 1).ofLp 0 * star ((h 1).ofLp 0) = 1 := by
      apply complex_mul_star_eq_one_of_norm_eq_one
      simp only [h, dlChannel_ofLp_apply, rhoD, one_mul, norm_sphericalPhase]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [printedGradBeta3W_def, gradBeta3W_def, herase, Finset.sum_singleton, Finset.sum_singleton]
      at h00
    rw [beta3Denom_eq'] at h00
    simp only [x_c, Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_mul, Matrix.trace_zero,
      map_zero, wD, sigmaD_sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
      outerProd_apply, hd1, smul_eq_mul, mul_one, Complex.ofReal_re] at h00
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hdiv : ((1 / 2 : ℝ) / Real.log 2) / 1 = ((1 / 2 : ℝ) / Real.log 2) / 2 := by
      simpa using h00
    have hinv : (1 : ℝ) = 2 := by
      field_simp [hlog2.ne'] at hdiv
      linarith
    norm_num at hinv
  have hq01 : qD 0 ≠ qD 1 := by
    intro hq
    have h1 := congrArg (fun v => v.ofLp 1) hq
    dsimp [qD] at h1
    norm_num at h1
  refine ⟨fun k => ?_, hq01, fun _ => by norm_num [wD], fun k => ?_, fun k => ?_,
    (mem_scaCone_iff x_c).mpr ⟨fun _ => Matrix.PosSemidef.zero, fun _ => Matrix.PosSemidef.zero,
      fun _ => le_rfl⟩, hneq⟩
  · fin_cases k
    · exact show InNearField 1 1 (WithLp.toLp 2 ![0, 0, 2]) from
        inNearField_one_of_sq_lt (by norm_num)
    · exact show InNearField 1 1 (WithLp.toLp 2 ![0, 1, 2]) from
        inNearField_one_of_sq_lt (by norm_num)
  · fin_cases k <;> norm_num [sigmaD_sq]
  · fin_cases k
    · exact hne_0
    · exact hne_1

/-- Feasible $K = 2$ USW instance with $\sigma_0^2 = 1 < \sigma_1^2 = 2$, taking `x_c` with
`W_c 0 = ((1 / 4 : ℝ) : ℂ) • outerProd (h 1) (h 1)` and `x` with `W 0 = 0`, where the slope of
`printedHatBeta3` at $k = 0$ is steeper than the true derivative, violating the global overestimate
bound (`printedHatBeta3 x_c x < beta3 x`) and consequently violating the SCA lower-bound property
(`hatWSR x_c x < printedHatWSR x_c x` and `tildeWSR x < printedHatWSR x_c x`). -/
theorem erratum_beta3_gt_printedHatBeta3 :
    let lam : ℝ := 1
    let P_D_max : ℝ := 1
    let P_U_max : ℝ := 1
    let sigmaBS_sq : ℝ := 1
    let t : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0, 0], WithLp.toLp 2 ![(-1 : ℝ), 1 / 4, 0]]
    let r : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![(1 : ℝ), 1 / 4, 0]]
    let qD : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 2], WithLp.toLp 2 ![0, 1, 2]]
    let qU : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, -1, 2]
    let qS : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => WithLp.toLp 2 ![0, 0, 3]
    let h := fun k => dlChannel lam 1 (qD k) t
    let f := fun j => ulChannel lam 1 (qU j) r
    let G := fun l => sensingChannel lam 1 (qS l) t r
    let H_SI := siChannel lam (1 / 2) t r
    let wS : Fin 1 → ℝ := fun _ => 0
    let wU : Fin 1 → ℝ := fun _ => 0
    let wD : Fin 2 → ℝ := fun _ => 1 / 2
    let sigmaD_sq : Fin 2 → ℝ := ![1, 2]
    let u : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => EuclideanSpace.single 0 1
    let b : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => EuclideanSpace.single 0 1
    let S_c : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 0
    let W_c : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![((1 / 4 : ℝ) : ℂ) • outerProd (h 1) (h 1), 0]
    let p_c : Fin 1 → ℝ := fun _ => 0
    let x_c : SCAVars 2 2 1 1 := (S_c, W_c, p_c)
    let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![0, 0]
    let x : SCAVars 2 2 1 1 := (S_c, W, p_c)
    IsSimplexWeightTriplet wS wU wD ∧
    IsFeasibleDLCovariance P_D_max S_c W_c ∧ IsFeasibleDLCovariance P_D_max S_c W ∧
    IsFeasibleULPower P_U_max p_c ∧
    x_c ∈ scaCone 2 2 1 1 ∧ x ∈ scaCone 2 2 1 1 ∧
    printedHatBeta3 wD h sigmaD_sq x_c x < beta3 wD h sigmaD_sq x ∧
    hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x <
      printedHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x ∧
    tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x <
      printedHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x := by
  intro lam P_D_max P_U_max sigmaBS_sq t r qD qU qS h f G H_SI wS wU wD sigmaD_sq u b
    S_c W_c p_c x_c W x
  have hh1_norm : ‖h 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [h, dlChannel_ofLp_apply, one_mul, norm_sphericalPhase]
    norm_num
  have hS_psd : ∀ l, (S_c l).PosSemidef := fun _ => Matrix.PosSemidef.zero
  have hWc_psd : ∀ k, (W_c k).PosSemidef := fun k => by
    fin_cases k
    · change (((1 / 4 : ℝ) : ℂ) • outerProd (h 1) (h 1)).PosSemidef
      have hs : ((1 / 4 : ℝ) : ℂ) • outerProd (h 1) (h 1) =
          (1 / 4 : ℝ) • outerProd (h 1) (h 1) := by
        ext i j; simp [Complex.real_smul]
      rw [hs]
      exact (posSemidef_outerProd_self (h 1)).smul (by norm_num)
    · exact Matrix.PosSemidef.zero
  have hW_psd : ∀ k, (W k).PosSemidef := fun k => by
    fin_cases k <;> exact Matrix.PosSemidef.zero
  have hp_nn : ∀ j, 0 ≤ p_c j := fun _ => le_rfl
  have hxc_mem : x_c ∈ scaCone 2 2 1 1 := (mem_scaCone_iff x_c).mpr ⟨hS_psd, hWc_psd, hp_nn⟩
  have hx_mem : x ∈ scaCone 2 2 1 1 := (mem_scaCone_iff x).mpr ⟨hS_psd, hW_psd, hp_nn⟩
  have hDL_c : IsFeasibleDLCovariance P_D_max S_c W_c := by
    rw [isFeasibleDLCovariance_iff]
    refine ⟨hS_psd, hWc_psd, ?_⟩
    simp only [S_c, W_c, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.trace_zero, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace_smul, P_D_max]
    rw [smul_eq_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      rclike_re_trace_outerProd_self, hh1_norm]
    norm_num
  have hDL : IsFeasibleDLCovariance P_D_max S_c W := by
    rw [isFeasibleDLCovariance_iff]
    refine ⟨hS_psd, hW_psd, ?_⟩
    simp [S_c, W, P_D_max]
  have hUL : IsFeasibleULPower P_U_max p_c := by
    rw [isFeasibleULPower_iff]
    intro j
    simp [p_c, P_U_max]
  have hh1_sq : RCLike.re (outerProd (h 1) (h 1) * outerProd (h 1) (h 1)).trace = 4 := by
    rw [re_trace_mul_outerProd, quadForm_outerProd_self, inner_self_eq_norm_sq_to_K]
    simp [hh1_norm]
    norm_num
  have hWc0_hh1 : RCLike.re (W_c 0 * outerProd (h 1) (h 1)).trace = 1 := by
    change RCLike.re
        ((((1 / 4 : ℝ) : ℂ) • outerProd (h 1) (h 1)) * outerProd (h 1) (h 1)).trace = 1
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, show (outerProd (h 1) (h 1) * outerProd (h 1) (h 1)).trace.re = 4
        from hh1_sq]
    norm_num
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hbeta3_x : beta3 wD h sigmaD_sq x = (1 / 2 : ℝ) * Real.logb 2 2 := by
    rw [beta3_def, Fin.sum_univ_two, beta3Denom_eq', beta3Denom_eq']
    simp only [x, S_c, W, herase0, herase1, Finset.sum_singleton, Finset.sum_const_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, Matrix.trace_zero,
      map_zero, sigmaD_sq, wD, Real.logb_one]
    norm_num
  have hbeta3_xc : beta3 wD h sigmaD_sq x_c = (1 / 2 : ℝ) * Real.logb 2 3 := by
    rw [beta3_def, Fin.sum_univ_two, beta3Denom_eq', beta3Denom_eq']
    simp only [x_c, S_c, herase0, herase1, Finset.sum_singleton, Finset.sum_const_zero, zero_add,
      sigmaD_sq, Matrix.cons_val_one, Matrix.cons_val_zero, wD]
    change (1 / 2 : ℝ) * Real.logb 2 (RCLike.re (W_c 1 * outerProd (h 0) (h 0)).trace + 1) +
        (1 / 2 : ℝ) * Real.logb 2 (RCLike.re (W_c 0 * outerProd (h 1) (h 1)).trace + 2) = _
    rw [hWc0_hh1, show W_c 1 = 0 from rfl, zero_mul, Matrix.trace_zero, map_zero, zero_add,
      Real.logb_one]
    norm_num
  have hprinted_val : printedHatBeta3 wD h sigmaD_sq x_c x =
      (1 / 2 : ℝ) * Real.logb 2 3 - (1 / 4 : ℝ) / Real.log 2 := by
    have hgradW_diff : (∑ k : Fin 2, RCLike.re
        ((printedGradBeta3W wD h sigmaD_sq x_c k)ᴴ * (W k - W_c k)).trace) =
        -(1 / 4 : ℝ) / Real.log 2 := by
      rw [Fin.sum_univ_two, show W 1 - W_c 1 = 0 from by simp [W, W_c], mul_zero,
        Matrix.trace_zero, map_zero, add_zero, show W 0 - W_c 0 = -W_c 0 from by simp [W],
        printedGradBeta3W_def, herase0, Finset.sum_singleton]
      have hden : RCLike.re (((∑ l, x_c.1 l) +
          ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 1, x_c.2.1 i) *
          outerProd (h 1) (h 1)).trace + sigmaD_sq 0 = 2 := by
        simp only [x_c, S_c, herase1, Finset.sum_singleton, Finset.sum_const_zero, zero_add]
        rw [hWc0_hh1]
        norm_num [sigmaD_sq]
      rw [hden, show W_c 0 = ((1 / 4 : ℝ) : ℂ) • outerProd (h 1) (h 1) from rfl,
        re_trace_real_smul_conjTranspose_neg_real_smul _ _
          (posSemidef_outerProd_self (h 1)).isHermitian, hh1_sq]
      norm_num [wD]
      ring
    rw [printedHatBeta3_def, hbeta3_xc, scaGradCLM_apply]
    simp only [x, x_c, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_self, mul_zero,
      Matrix.trace_zero, map_zero, Finset.sum_const_zero, add_zero, hgradW_diff]
    ring
  have hhat_val : hatBeta3 wD h sigmaD_sq x_c x =
      (1 / 2 : ℝ) * Real.logb 2 3 - (1 / 6 : ℝ) / Real.log 2 := by
    have hgradW_diff : (∑ k : Fin 2, RCLike.re
        ((gradBeta3W wD h sigmaD_sq x_c k)ᴴ * (W k - W_c k)).trace) =
        -(1 / 6 : ℝ) / Real.log 2 := by
      rw [Fin.sum_univ_two, show W 1 - W_c 1 = 0 from by simp [W, W_c], mul_zero,
        Matrix.trace_zero, map_zero, add_zero, show W 0 - W_c 0 = -W_c 0 from by simp [W],
        gradBeta3W_def, herase0, Finset.sum_singleton, beta3Denom_eq']
      have hden : RCLike.re (((∑ l, x_c.1 l) +
          ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 1, x_c.2.1 i) *
          outerProd (h 1) (h 1)).trace + sigmaD_sq 1 = 3 := by
        simp only [x_c, S_c, herase1, Finset.sum_singleton, Finset.sum_const_zero, zero_add]
        rw [hWc0_hh1]
        norm_num [sigmaD_sq]
      rw [hden, show W_c 0 = ((1 / 4 : ℝ) : ℂ) • outerProd (h 1) (h 1) from rfl,
        re_trace_real_smul_conjTranspose_neg_real_smul _ _
          (posSemidef_outerProd_self (h 1)).isHermitian, hh1_sq]
      norm_num [wD]
      ring
    rw [hatBeta3_def, hbeta3_xc, scaGradCLM_apply]
    simp only [x, x_c, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_self, mul_zero,
      Matrix.trace_zero, map_zero, Finset.sum_const_zero, add_zero, hgradW_diff]
    ring
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hprinted_lt : printedHatBeta3 wD h sigmaD_sq x_c x < beta3 wD h sigmaD_sq x := by
    rw [hprinted_val, hbeta3_x, Real.logb, Real.logb]
    have h3 : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h32 : Real.log (3 / 2 : ℝ) < 1 / 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
      linarith
    have hdiff : (1 / 2 : ℝ) * (Real.log 2 / Real.log 2) -
        ((1 / 2 : ℝ) * ((Real.log 2 + Real.log (3 / 2)) / Real.log 2) -
          (1 / 4 : ℝ) / Real.log 2) = (1 / 2 - Real.log (3 / 2)) / (2 * Real.log 2) := by
      field_simp [hlog2_pos.ne']
      ring
    have hpos : 0 < (1 / 2 - Real.log (3 / 2)) / (2 * Real.log 2) :=
      div_pos (by linarith) (by linarith)
    rw [h3]
    linarith
  have hprinted_lt_hat :
      printedHatBeta3 wD h sigmaD_sq x_c x < hatBeta3 wD h sigmaD_sq x_c x := by
    rw [hprinted_val, hhat_val]
    have hlt : (1 / 6 : ℝ) / Real.log 2 < (1 / 4 : ℝ) / Real.log 2 :=
      div_lt_div_of_pos_right (by norm_num) hlog2_pos
    linarith
  have ha1_eq : alpha1 wS f G H_SI sigmaBS_sq u x = 0 := by
    rw [alpha1_def, Fin.sum_univ_one]; dsimp [wS]; ring
  have ha2_eq : alpha2 wU f G H_SI sigmaBS_sq b x = 0 := by
    rw [alpha2_def, Fin.sum_univ_one]; dsimp [wU]; ring
  have hb1_eq : beta1 wS f G H_SI sigmaBS_sq u x = 0 := by
    rw [beta1_def, Fin.sum_univ_one]; dsimp [wS]; ring
  have hb2_eq : beta2 wU f G H_SI sigmaBS_sq b x = 0 := by
    rw [beta2_def, Fin.sum_univ_one]; dsimp [wU]; ring
  have hhb1_eq : hatBeta1 wS f G H_SI sigmaBS_sq u x_c x = 0 := by
    have hg1c : gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c = 0 := by
      rw [gradBeta1Cov_def]
      simp only [wS, zero_div, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    have hg1p : gradBeta1P wS f G H_SI sigmaBS_sq u x_c = 0 := by
      ext j
      rw [gradBeta1P_def]
      simp only [wS, zero_div, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
    have hb1c : beta1 wS f G H_SI sigmaBS_sq u x_c = 0 := by
      rw [beta1_def, Fin.sum_univ_one]; dsimp [wS]; ring
    rw [hatBeta1_def, hb1c, hg1c, hg1p]
    simp [scaGradCLM_apply]
  have hhb2_eq : hatBeta2 wU f G H_SI sigmaBS_sq b x_c x = 0 := by
    have hg2c : gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c = 0 := by
      rw [gradBeta2Cov_def]
      simp only [wU, zero_div, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    have hg2p : gradBeta2P wU f G H_SI sigmaBS_sq b x_c = 0 := by
      ext j
      rw [gradBeta2P_def]
      simp only [wU, zero_div, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
    have hb2c : beta2 wU f G H_SI sigmaBS_sq b x_c = 0 := by
      rw [beta2_def, Fin.sum_univ_one]; dsimp [wU]; ring
    rw [hatBeta2_def, hb2c, hg2c, hg2p]
    simp [scaGradCLM_apply]
  have hhat_lt : hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x <
      printedHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x := by
    rw [hatWSR_def, printedHatWSR_def]
    linarith
  have hwsr_lt : tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x <
      printedHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x := by
    rw [tildeWSR_def, printedHatWSR_def, ha1_eq, ha2_eq, hb1_eq, hb2_eq, hhb1_eq, hhb2_eq]
    linarith
  have hSimplex : IsSimplexWeightTriplet wS wU wD :=
    (isSimplexWeightTriplet_iff wS wU wD).mpr
      ⟨fun _ => by norm_num [wS], fun _ => by norm_num [wU], fun _ => by norm_num [wD],
        by simp [wS, wU, wD]⟩
  exact ⟨hSimplex, hDL_c, hDL, hUL, hxc_mem, hx_mem, hprinted_lt, hhat_lt, hwsr_lt⟩

end

end Papers.arxiv_2412_19470
