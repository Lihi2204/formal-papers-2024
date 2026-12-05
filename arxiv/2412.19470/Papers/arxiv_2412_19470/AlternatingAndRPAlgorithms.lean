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
public import Papers.arxiv_2412_19470.SDRTightnessAndSCA
public import Papers.arxiv_2412_19470.AntennaPositionMatching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Alternating Optimization, Random Position, Overall Algorithm, and Convergence/Complexity

This module formalizes Sections III-A3, III-B, III-D, and III-E of `arXiv:2412.19470v1`
(*Movable Antenna-Aided Near-Field Integrated Sensing and Communication*) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Algorithm 2 (AO, `MA_ISAC.tex:305-322`)**: single alternating update `aoStep`,
  bounded loop `aoLoop`, `algorithm2AO`, feasibility preservation (`aoStep_feasible`,
  `algorithm2AO_feasible`), exact two-step ascent (43) (`aoStep_mono`, `algorithm2AO_mono`), and
  unbounded sequence `aoSeq`.
- **Uniform finite-resource upper bound & exact convergence (`MA_ISAC.tex:416-423`)**: positive
  semidefinite trace-Rayleigh bound `quadForm_posSemidef_le_re_trace_mul_norm_sq`, uniform bounds
  `weightedSumRate_le_finiteResourceBound` and position-independent
  `jointWSR_le_finiteResourceBound`, monotonicity `monotone_aoSeq_wsr`, and convergence
  `tendsto_algorithm2AO_wsr`.
- **Algorithm 3 (RP, `MA_ISAC.tex:325-342`)**: `algorithm3RP` maximizing over $\Gamma$
  candidate position pairs, with C1--C7 feasibility (`algorithm3RP_feasible`) and candidate
  optimality (`algorithm3RP_optimal_over_candidates`, `algorithm3RP_ge_initial`).
- **Algorithm 5 (Overall, `MA_ISAC.tex:400-413`)**: `algorithm5Overall`
  composing `algorithm3RP` with `apmAlgorithm4` and port permutation, preserving C1--C7
  (`algorithm5Overall_feasible`) and exact `jointWSR` (`algorithm5Overall_wsr_eq_rp`).
- **Computational complexity (`MA_ISAC.tex:424`)**: `receiveBeamformingCost`, `scaStepCost`,
  `aoCost` ($o_1$), `apmCost` ($o_2$), `overallCost` ($\Gamma o_1 + o_2$), and exact linkage
  `apmAlgorithm4_eval_count_eq_o2`.

## Source correspondence

- Section III-A3, `MA_ISAC.tex:303-322`, Algorithm 2.
- Section III-B, `MA_ISAC.tex:323-343`, Algorithm 3.
- Section III-D, `MA_ISAC.tex:399-414`, Algorithm 5.
- Section III-E, `MA_ISAC.tex:415-425`, equation (43) and complexity analysis.

## Formalization Notes

None in Sections III-A3, III-B, III-D, and III-E (`MA_ISAC.tex:303-343, 399-425`).
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace Topology

noncomputable section

/-! ### Part 1: Algorithm 2 (Alternating Optimization) and Monotone Ascent (Eq. 43) -/

/-- Tuple of inner-layer AO variables
$(\{\mathbf{u}_l\}, \{\mathbf{b}_j\}, \{\mathbf{S}_l\}, \{\mathbf{w}_k\}, \{p_j\})$. -/
abbrev AOVars (N M K J L : ℕ) : Type :=
  (Fin L → EuclideanSpace ℂ (Fin M)) × (Fin J → EuclideanSpace ℂ (Fin M)) ×
    (Fin L → Matrix (Fin N) (Fin N) ℂ) × (Fin K → EuclideanSpace ℂ (Fin N)) × (Fin J → ℝ)

section Algorithm2AO

variable {N M K J L : ℕ} [NeZero M] [NeZero L]

/-- Single alternating optimization step: updates receive beamformers `(u', b')` in closed form
via `uswOptSensingBeamformer` and `totalOptUlBeamformer`, then updates `(S', w', p')` via
`algorithm1SCA`. -/
def aoStep (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (S_c : Fin L → Matrix (Fin N) (Fin N) ℂ) (w_c : Fin K → EuclideanSpace ℂ (Fin N))
    (p_c : Fin J → ℝ) : AOVars N M K J L :=
  let R_c := txCovariance S_c w_c
  let u' := uswOptSensingBeamformer lam qS r f G H_SI R_c p_c sigmaBS_sq
  let b' := totalOptUlBeamformer f G H_SI R_c p_c sigmaBS_sq
  let scaOut := algorithm1SCA wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u' b'
    P_D_max P_U_max eps C_SCA S_c w_c p_c
  (u', b', scaOut.1, scaOut.2.1, scaOut.2.2)

theorem aoStep_def (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (S_c : Fin L → Matrix (Fin N) (Fin N) ℂ) (w_c : Fin K → EuclideanSpace ℂ (Fin N))
    (p_c : Fin J → ℝ) :
    aoStep lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
        S_c w_c p_c =
      let R_c := txCovariance S_c w_c
      let u' := uswOptSensingBeamformer lam qS r f G H_SI R_c p_c sigmaBS_sq
      let b' := totalOptUlBeamformer f G H_SI R_c p_c sigmaBS_sq
      let scaOut := algorithm1SCA wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u' b'
        P_D_max P_U_max eps C_SCA S_c w_c p_c
      (u', b', scaOut.1, scaOut.2.1, scaOut.2.2) := by
  rfl

/-- `aoStep` preserves inner-layer feasibility C1--C4. -/
theorem aoStep_feasible (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ)
    {S_c : Fin L → Matrix (Fin N) (Fin N) ℂ} {w_c : Fin K → EuclideanSpace ℂ (Fin N)}
    {p_c : Fin J → ℝ} (hDL : IsFeasibleDLBeamforming P_D_max S_c w_c)
    (hUL : IsFeasibleULPower P_U_max p_c) :
    let out := aoStep lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
      S_c w_c p_c
    IsFeasibleInner P_D_max P_U_max out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 := by
  have hS : ∀ l, (S_c l).PosSemidef := ((isFeasibleDLBeamforming_iff _ _ _).mp hDL).1
  have hR : (txCovariance S_c w_c).PosSemidef := posSemidef_txCovariance hS w_c
  have hp : ∀ j, 0 ≤ p_c j := fun j => ((isFeasibleULPower_iff _ _).mp hUL j).1
  have hu' : IsUnitNormFamily
      (uswOptSensingBeamformer lam qS r f G H_SI (txCovariance S_c w_c) p_c sigmaBS_sq) :=
    isUnitNormFamily_uswOptSensingBeamformer lam qS r f G H_SI hR hp hBS
  have hb' : IsUnitNormFamily
      (totalOptUlBeamformer f G H_SI (txCovariance S_c w_c) p_c sigmaBS_sq) :=
    isUnitNormFamily_totalOptUlBeamformer f G H_SI hR hp hBS
  have hsca := algorithm1SCA_feasible hwS hwU hwD f h G H_SI hBS hD hu' hb' hPD hPU eps C_SCA
    hDL hUL
  exact (isFeasibleInner_iff _ _ _ _ _ _ _).mpr ⟨hu', hb', hsca.1, hsca.2⟩

/-- Two-step monotone ascent of `aoStep`: the closed-form receive-beamforming update and the SCA
transmit/power update each nondecrease `weightedSumRate`. -/
theorem aoStep_mono (lam : ℝ) (rhoS : Fin L → ℂ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    {G : Fin L → Matrix (Fin M) (Fin N) ℂ}
    (hG : ∀ l, G l = sensingChannel lam (rhoS l) (qS l) t r)
    (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ)
    {u_c : Fin L → EuclideanSpace ℂ (Fin M)} {b_c : Fin J → EuclideanSpace ℂ (Fin M)}
    {S_c : Fin L → Matrix (Fin N) (Fin N) ℂ} {w_c : Fin K → EuclideanSpace ℂ (Fin N)}
    {p_c : Fin J → ℝ} (hfeas : IsFeasibleInner P_D_max P_U_max u_c b_c S_c w_c p_c) :
    let nxt := aoStep lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
      S_c w_c p_c
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u_c b_c S_c w_c p_c ≤
        weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq nxt.1 nxt.2.1 S_c w_c p_c ∧
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq nxt.1 nxt.2.1 S_c w_c p_c ≤
        weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
          nxt.1 nxt.2.1 nxt.2.2.1 nxt.2.2.2.1 nxt.2.2.2.2 := by
  obtain ⟨hu, hb, hDL, hUL⟩ := (isFeasibleInner_iff _ _ _ _ _ _ _).mp hfeas
  have hS : ∀ l, (S_c l).PosSemidef := ((isFeasibleDLBeamforming_iff _ _ _).mp hDL).1
  have hR : (txCovariance S_c w_c).PosSemidef := posSemidef_txCovariance hS w_c
  have hp : ∀ j, 0 ≤ p_c j := fun j => ((isFeasibleULPower_iff _ _).mp hUL j).1
  have hu' : IsUnitNormFamily
      (uswOptSensingBeamformer lam qS r f G H_SI (txCovariance S_c w_c) p_c sigmaBS_sq) :=
    isUnitNormFamily_uswOptSensingBeamformer lam qS r f G H_SI hR hp hBS
  have hb' : IsUnitNormFamily
      (totalOptUlBeamformer f G H_SI (txCovariance S_c w_c) p_c sigmaBS_sq) :=
    isUnitNormFamily_totalOptUlBeamformer f G H_SI hR hp hBS
  refine ⟨?_, ?_⟩
  · exact weightedSumRate_le_optReceive lam rhoS qS t r hwS hwU wD f h hG H_SI hBS sigmaD_sq
      hS w_c hp hu hb
  · exact algorithm1SCA_mono hwS hwU hwD f h G H_SI hBS hD hu' hb' hPD hPU eps C_SCA hDL hUL

/-- Bounded repeat-until alternating optimization loop stopping early whenever the WSR increment
drops below `eps_tilde` or after `rem` iterations. -/
def aoLoop (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) :
    ℕ → AOVars N M K J L → AOVars N M K J L
  | 0, x_c => x_c
  | rem + 1, x_c =>
    let nxt := aoStep lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
      x_c.2.2.1 x_c.2.2.2.1 x_c.2.2.2.2
    let inc := weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        nxt.1 nxt.2.1 nxt.2.2.1 nxt.2.2.2.1 nxt.2.2.2.2 -
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        x_c.1 x_c.2.1 x_c.2.2.1 x_c.2.2.2.1 x_c.2.2.2.2
    if inc < eps_tilde then nxt
    else aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
      eps_tilde rem nxt

@[simp]
theorem aoLoop_zero (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (x_c : AOVars N M K J L) :
    aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
      eps_tilde 0 x_c = x_c := by
  rfl

theorem aoLoop_succ (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (rem : ℕ) (x_c : AOVars N M K J L) :
    aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
        eps_tilde (rem + 1) x_c =
      let nxt := aoStep lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps
        C_SCA x_c.2.2.1 x_c.2.2.2.1 x_c.2.2.2.2
      let inc := weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
          nxt.1 nxt.2.1 nxt.2.2.1 nxt.2.2.2.1 nxt.2.2.2.2 -
        weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
          x_c.1 x_c.2.1 x_c.2.2.1 x_c.2.2.2.1 x_c.2.2.2.2
      if inc < eps_tilde then nxt
      else aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
        eps_tilde rem nxt := by
  rfl

/-- Finite-horizon alternating optimization solver for the inner-layer variables with maximum
iteration count `C_tilde` and convergence tolerance `eps_tilde`. -/
def algorithm2AO (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (C_tilde : ℕ)
    (x₀ : AOVars N M K J L) : AOVars N M K J L :=
  aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
    eps_tilde C_tilde x₀

theorem algorithm2AO_def (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (C_tilde : ℕ)
    (x₀ : AOVars N M K J L) :
    algorithm2AO lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
        eps_tilde C_tilde x₀ =
      aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
        eps_tilde C_tilde x₀ := by
  rfl

private lemma aoLoop_feasible (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) :
    ∀ (rem : ℕ) (x_c : AOVars N M K J L),
      IsFeasibleInner P_D_max P_U_max x_c.1 x_c.2.1 x_c.2.2.1 x_c.2.2.2.1 x_c.2.2.2.2 →
      let out := aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max
        eps C_SCA eps_tilde rem x_c
      IsFeasibleInner P_D_max P_U_max out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2
  | 0, _, hfeas => hfeas
  | rem + 1, x_c, hfeas => by
    dsimp [aoLoop]
    obtain ⟨_, _, hDL, hUL⟩ := (isFeasibleInner_iff _ _ _ _ _ _ _).mp hfeas
    have hnxt := aoStep_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA hDL hUL
    split_ifs
    · exact hnxt
    · exact aoLoop_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA eps_tilde
        rem _ hnxt

private lemma aoLoop_mono (lam : ℝ) (rhoS : Fin L → ℂ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    {G : Fin L → Matrix (Fin M) (Fin N) ℂ}
    (hG : ∀ l, G l = sensingChannel lam (rhoS l) (qS l) t r)
    (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) :
    ∀ (rem : ℕ) (x_c : AOVars N M K J L),
      IsFeasibleInner P_D_max P_U_max x_c.1 x_c.2.1 x_c.2.2.1 x_c.2.2.2.1 x_c.2.2.2.2 →
      let out := aoLoop lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max
        eps C_SCA eps_tilde rem x_c
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
          x_c.1 x_c.2.1 x_c.2.2.1 x_c.2.2.2.1 x_c.2.2.2.2 ≤
        weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
          out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2
  | 0, _, _ => le_rfl
  | rem + 1, x_c, hfeas => by
    dsimp [aoLoop]
    obtain ⟨_, _, hDL, hUL⟩ := (isFeasibleInner_iff _ _ _ _ _ _ _).mp hfeas
    have hnxt_feas :=
      aoStep_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA hDL hUL
    have hmono :=
      aoStep_mono lam rhoS qS t r hwS hwU hwD f h hG H_SI hBS hD hPD hPU eps C_SCA hfeas
    have hstep_le := hmono.1.trans hmono.2
    split_ifs
    · exact hstep_le
    · exact hstep_le.trans (aoLoop_mono lam rhoS qS t r hwS hwU hwD f h hG H_SI hBS hD hPD hPU
        eps C_SCA eps_tilde rem _ hnxt_feas)

/-- Feasibility preservation (C1--C4) for `algorithm2AO`. -/
theorem algorithm2AO_feasible (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (C_tilde : ℕ) {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2) :
    let out := algorithm2AO lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde x₀
    IsFeasibleInner P_D_max P_U_max out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 := by
  rw [algorithm2AO_def]
  exact aoLoop_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA eps_tilde
    C_tilde x₀ hfeas

/-- Monotonic weighted sum-rate ascent for `algorithm2AO`. -/
theorem algorithm2AO_mono (lam : ℝ) (rhoS : Fin L → ℂ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    {G : Fin L → Matrix (Fin M) (Fin N) ℂ}
    (hG : ∀ l, G l = sensingChannel lam (rhoS l) (qS l) t r)
    (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (C_tilde : ℕ) {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2) :
    let out := algorithm2AO lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde x₀
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2 ≤
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 := by
  rw [algorithm2AO_def]
  exact aoLoop_mono lam rhoS qS t r hwS hwU hwD f h hG H_SI hBS hD hPD hPU eps C_SCA eps_tilde
    C_tilde x₀ hfeas

/-- Unbounded alternating optimization iteration sequence `c ↦ x^c` for asymptotic convergence
analysis. -/
def aoSeq (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (x₀ : AOVars N M K J L) : ℕ → AOVars N M K J L
  | 0 => x₀
  | c + 1 =>
    let prev := aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA x₀ c
    aoStep lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
      prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2

@[simp]
theorem aoSeq_zero (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (x₀ : AOVars N M K J L) :
    aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA x₀ 0 =
      x₀ := by
  rfl

@[simp]
theorem aoSeq_succ (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (x₀ : AOVars N M K J L) (c : ℕ) :
    aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA x₀ (c + 1) =
      let prev := aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA x₀ c
      aoStep lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA
        prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2 := by
  rfl

/-- Every iterate of `aoSeq` satisfies C1--C4 (`IsFeasibleInner`). -/
theorem aoSeq_feasible (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ)
    {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2) :
    ∀ c : ℕ,
      let x := aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA x₀ c
      IsFeasibleInner P_D_max P_U_max x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  | 0 => hfeas
  | c + 1 => by
    have ih := aoSeq_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA hfeas c
    obtain ⟨_, _, hDL, hUL⟩ := (isFeasibleInner_iff _ _ _ _ _ _ _).mp ih
    exact aoStep_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA hDL hUL

end Algorithm2AO

/-! ### Part 2: Uniform Finite-Resource Upper Bound and Exact Convergence (Section III-E) -/

section ResourceUpperBound

private lemma inner_eq_star_dotProduct' {m : Type*} [Fintype m] (x y : EuclideanSpace ℂ m) :
    inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Trace-Rayleigh inequality $\mathbf{v}^H Q \mathbf{v} \le \mathrm{Re}\,\mathrm{Tr}(Q)
\|\mathbf{v}\|_2^2$ for any $Q \succeq \mathbf{0}$, deduced from
$(\|\mathbf{v}\|_2^2 \mathbf{I} - \mathbf{v} \mathbf{v}^H) \succeq \mathbf{0}$ and
`Matrix.PosSemidef.re_trace_mul_nonneg`. -/
theorem quadForm_posSemidef_le_re_trace_mul_norm_sq {n : Type*} [Fintype n]
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) (v : EuclideanSpace ℂ n) :
    quadForm Q v ≤ RCLike.re Q.trace * ‖v‖ ^ 2 := by
  classical
  let P : Matrix n n ℂ := ((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - outerProd v v
  have hIdHerm : (((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hPHerm : P.IsHermitian := hIdHerm.sub (posSemidef_outerProd_self v).isHermitian
  have hP : P.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hPHerm fun x => ?_
    let u : EuclideanSpace ℂ n := WithLp.toLp 2 x
    change (0 : ℂ) ≤ star u.ofLp ⬝ᵥ (P *ᵥ u.ofLp)
    rw [← coe_quadForm_of_isHermitian hPHerm u, ← Complex.ofReal_zero, Complex.real_le_real]
    have hcs : ‖inner ℂ v u‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 : ‖inner ℂ v u‖ ^ 2 ≤ (‖v‖ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v u) 2
      linarith [mul_pow ‖v‖ ‖u‖ 2]
    have h1 : quadForm (((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) u = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [quadForm_smul_real_left, quadForm_one]
    have h2 : P = ((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - outerProd v v := rfl
    rw [h2, quadForm_sub_left, h1, quadForm_outerProd_self]
    linarith
  have htr : 0 ≤ RCLike.re (P * Q).trace := hP.re_trace_mul_nonneg hQ
  have hexp : P * Q = ((‖v‖ ^ 2 : ℝ) : ℂ) • Q - outerProd v v * Q := by
    dsimp [P]; rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [hexp, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, map_sub,
    ← quadForm_eq_re_trace_outerProd_mul] at htr
  rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re] at htr
  linarith

private lemma norm_sq_conjTranspose_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m) :
    ‖(WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp) : EuclideanSpace ℂ n)‖ ^ 2 ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : n, ‖(Aᴴ *ᵥ u.ofLp) j‖ ^ 2 ≤ (∑ i : m, ‖A i j‖ ^ 2) * ‖u‖ ^ 2 := by
    intro j
    let col : EuclideanSpace ℂ m := WithLp.toLp 2 fun i => A i j
    have hmul : (Aᴴ *ᵥ u.ofLp) j = inner ℂ col u := by
      rw [inner_eq_star_dotProduct']
      simp [Matrix.mulVec, dotProduct, col]
    have hcs : ‖inner ℂ col u‖ ^ 2 ≤ ‖col‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 : ‖inner ℂ col u‖ ^ 2 ≤ (‖col‖ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm col u) 2
      linarith [mul_pow ‖col‖ ‖u‖ 2]
    have hcol : ‖col‖ ^ 2 = ∑ i : m, ‖A i j‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    rw [hmul, ← hcol]; exact hcs
  calc ∑ j : n, ‖(Aᴴ *ᵥ u.ofLp) j‖ ^ 2
      ≤ ∑ j : n, (∑ i : m, ‖A i j‖ ^ 2) * ‖u‖ ^ 2 := Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : n, ∑ i : m, ‖A i j‖ ^ 2) * ‖u‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * ‖u‖ ^ 2 := by rw [Finset.sum_comm]

private lemma quadForm_conj_mul_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) {R : Matrix n n ℂ} (hR : R.PosSemidef) (u : EuclideanSpace ℂ m) :
    quadForm (A * R * Aᴴ) u ≤ RCLike.re R.trace * ((∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖u‖ ^ 2) := by
  rw [quadForm_conj_mul_conjTranspose]
  have h1 := quadForm_posSemidef_le_re_trace_mul_norm_sq hR
    (WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp) : EuclideanSpace ℂ n)
  have htr : 0 ≤ RCLike.re R.trace :=
    (RCLike.nonneg_iff.mp (by simpa using hR.trace_nonneg)).1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_sq_conjTranspose_mulVec_le A u) htr)

private lemma re_trace_txCovariance_le {N K L : ℕ} {P_D_max : ℝ}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)}
    (hDL : IsFeasibleDLBeamforming P_D_max S w) :
    RCLike.re (txCovariance S w).trace ≤ P_D_max := by
  obtain ⟨_, hP⟩ := (isFeasibleDLBeamforming_iff _ _ _).mp hDL
  rw [txCovariance_def, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_sum,
    map_add, map_sum, map_sum]
  simpa only [rclike_re_trace_outerProd_self] using hP

private lemma norm_sq_dlBeamformer_le {N K L : ℕ} {P_D_max : ℝ}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)}
    (hDL : IsFeasibleDLBeamforming P_D_max S w) (k : Fin K) :
    ‖w k‖ ^ 2 ≤ P_D_max := by
  obtain ⟨hS, hP⟩ := (isFeasibleDLBeamforming_iff _ _ _).mp hDL
  have hS_nn : 0 ≤ ∑ l, RCLike.re (S l).trace := Finset.sum_nonneg fun l _ =>
    (RCLike.nonneg_iff.mp (by simpa using (hS l).trace_nonneg)).1
  have hk_le : ‖w k‖ ^ 2 ≤ ∑ i : Fin K, ‖w i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖w i‖) (Finset.mem_univ k)
  linarith

private lemma posSemidef_finset_sum_ao {m ι : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_real_smul_ao {m : Type*} {A : Matrix m m ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef := by
  have hsmul : ((c : ℂ) • A) = c • A := by ext i j; simp [Complex.real_smul]
  rw [hsmul]; exact hA.smul hc

private lemma sigmaBS_le_quadForm_sensingInterfCov {N M J L : ℕ}
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {p : Fin J → ℝ} (hp : ∀ j, 0 ≤ p j) (sigmaBS_sq : ℝ) (l : Fin L)
    {u_l : EuclideanSpace ℂ (Fin M)} (hu : ‖u_l‖ ^ 2 = 1) :
    sigmaBS_sq ≤ quadForm (sensingInterfCov f G H_SI R p sigmaBS_sq l) u_l := by
  classical
  rw [sensingInterfCov_def, quadForm_add_left, quadForm_add_left, quadForm_smul_real_left,
    quadForm_one, hu, mul_one]
  have h1 : 0 ≤ quadForm (∑ j, (p j : ℂ) • outerProd (f j) (f j)) u_l :=
    quadForm_nonneg_of_posSemidef (posSemidef_finset_sum_ao Finset.univ _ fun j _ =>
      posSemidef_real_smul_ao (posSemidef_outerProd_self (f j)) (hp j)) u_l
  have h2 : 0 ≤ quadForm (sensingInterfChannel G H_SI l * R *
      (sensingInterfChannel G H_SI l)ᴴ) u_l :=
    quadForm_nonneg_of_posSemidef (hR.mul_mul_conjTranspose_same _) u_l
  linarith

private lemma sigmaBS_le_quadForm_ulInterfCov {N M J L : ℕ}
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {p : Fin J → ℝ} (hp : ∀ j, 0 ≤ p j) (sigmaBS_sq : ℝ) (j : Fin J)
    {b_j : EuclideanSpace ℂ (Fin M)} (hb : ‖b_j‖ ^ 2 = 1) :
    sigmaBS_sq ≤ quadForm (ulInterfCov f G H_SI R p sigmaBS_sq j) b_j := by
  classical
  rw [ulInterfCov_def, quadForm_add_left, quadForm_add_left, quadForm_smul_real_left,
    quadForm_one, hb, mul_one]
  have h1 : 0 ≤ quadForm (∑ i ∈ Finset.univ.erase j, (p i : ℂ) • outerProd (f i) (f i)) b_j :=
    quadForm_nonneg_of_posSemidef (posSemidef_finset_sum_ao (Finset.univ.erase j) _ fun i _ =>
      posSemidef_real_smul_ao (posSemidef_outerProd_self (f i)) (hp i)) b_j
  have h2 : 0 ≤ quadForm (totalEchoChannel G H_SI * R * (totalEchoChannel G H_SI)ᴴ) b_j :=
    quadForm_nonneg_of_posSemidef (hR.mul_mul_conjTranspose_same _) b_j
  linarith

/-- Explicit uniform upper bound on `weightedSumRate` across all inner-layer feasible points
(`IsFeasibleInner`) for fixed channels `(f, h, G)`. -/
def finiteResourceBound {N M K J L : ℕ}
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (P_D_max P_U_max sigmaBS_sq : ℝ)
    (sigmaD_sq : Fin K → ℝ) : ℝ :=
  Real.logb 2 (1 + (P_D_max * ∑ l, ∑ i, ∑ j, ‖G l i j‖ ^ 2) / sigmaBS_sq +
    (P_U_max * ∑ j, ‖f j‖ ^ 2) / sigmaBS_sq + ∑ k, (P_D_max * ‖h k‖ ^ 2) / sigmaD_sq k)

theorem finiteResourceBound_def {N M K J L : ℕ}
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (P_D_max P_U_max sigmaBS_sq : ℝ)
    (sigmaD_sq : Fin K → ℝ) :
    finiteResourceBound f h G P_D_max P_U_max sigmaBS_sq sigmaD_sq =
      Real.logb 2 (1 + (P_D_max * ∑ l, ∑ i, ∑ j, ‖G l i j‖ ^ 2) / sigmaBS_sq +
        (P_U_max * ∑ j, ‖f j‖ ^ 2) / sigmaBS_sq +
        ∑ k, (P_D_max * ‖h k‖ ^ 2) / sigmaD_sq k) := by
  rfl

private lemma weightedSumRate_le_weights_mul_finiteResourceBound {N M K J L : ℕ}
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {P_D_max P_U_max sigmaBS_sq : ℝ} (hPD : 0 ≤ P_D_max) (hPU : 0 ≤ P_U_max)
    (hBS : 0 < sigmaBS_sq) {sigmaD_sq : Fin K → ℝ} (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)}
    {p : Fin J → ℝ} (hfeas : IsFeasibleInner P_D_max P_U_max u b S w p) :
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p ≤
      ((∑ l, wS l) + (∑ j, wU j) + (∑ k, wD k)) *
        finiteResourceBound f h G P_D_max P_U_max sigmaBS_sq sigmaD_sq := by
  obtain ⟨hu, hb, hDL, hUL⟩ := (isFeasibleInner_iff _ _ _ _ _ _ _).mp hfeas
  have hS : ∀ l, (S l).PosSemidef := ((isFeasibleDLBeamforming_iff _ _ _).mp hDL).1
  have hR : (txCovariance S w).PosSemidef := posSemidef_txCovariance hS w
  have hp : ∀ j, 0 ≤ p j := fun j => ((isFeasibleULPower_iff _ _).mp hUL j).1
  have hp_le : ∀ j, p j ≤ P_U_max := fun j => ((isFeasibleULPower_iff _ _).mp hUL j).2
  set B : ℝ := (P_D_max * ∑ l, ∑ i, ∑ j, ‖G l i j‖ ^ 2) / sigmaBS_sq +
    (P_U_max * ∑ j, ‖f j‖ ^ 2) / sigmaBS_sq + ∑ k, (P_D_max * ‖h k‖ ^ 2) / sigmaD_sq k
  have hFrob_nn : ∀ l, 0 ≤ ∑ i, ∑ j, ‖G l i j‖ ^ 2 := fun l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB1_nn : 0 ≤ (P_D_max * ∑ l, ∑ i, ∑ j, ‖G l i j‖ ^ 2) / sigmaBS_sq :=
    div_nonneg (mul_nonneg hPD (Finset.sum_nonneg fun l _ => hFrob_nn l)) hBS.le
  have hB2_nn : 0 ≤ (P_U_max * ∑ j, ‖f j‖ ^ 2) / sigmaBS_sq :=
    div_nonneg (mul_nonneg hPU (Finset.sum_nonneg fun j _ => sq_nonneg _)) hBS.le
  have hB3_nn : 0 ≤ ∑ k, (P_D_max * ‖h k‖ ^ 2) / sigmaD_sq k :=
    Finset.sum_nonneg fun k _ => div_nonneg (mul_nonneg hPD (sq_nonneg _)) (hD k).le
  have hS_rate : ∀ l, sensingRate f G H_SI (txCovariance S w) p sigmaBS_sq l (u l) ≤
      finiteResourceBound f h G P_D_max P_U_max sigmaBS_sq sigmaD_sq := by
    intro l
    have hul := (isUnitNormFamily_iff u).mp hu l
    have hnum : quadForm (G l * txCovariance S w * (G l)ᴴ) (u l) ≤
        P_D_max * ∑ i, ∑ j, ‖G l i j‖ ^ 2 := by
      have h1 := quadForm_conj_mul_le_frobenius (G l) hR (u l)
      rw [hul, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (re_trace_txCovariance_le hDL) (hFrob_nn l))
    have hden := sigmaBS_le_quadForm_sensingInterfCov f G H_SI hR hp sigmaBS_sq l hul
    have hsinr : sensingSINR f G H_SI (txCovariance S w) p sigmaBS_sq l (u l) ≤ B := by
      rw [sensingSINR_def]
      have hdiv : quadForm (G l * txCovariance S w * (G l)ᴴ) (u l) /
          quadForm (sensingInterfCov f G H_SI (txCovariance S w) p sigmaBS_sq l) (u l) ≤
          (P_D_max * ∑ i, ∑ j, ‖G l i j‖ ^ 2) / sigmaBS_sq :=
        div_le_div₀ (mul_nonneg hPD (hFrob_nn l)) hnum hBS hden
      have hle : (P_D_max * ∑ i, ∑ j, ‖G l i j‖ ^ 2) / sigmaBS_sq ≤
          (P_D_max * ∑ l', ∑ i, ∑ j, ‖G l' i j‖ ^ 2) / sigmaBS_sq :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun l' _ => hFrob_nn l') (Finset.mem_univ l)) hPD) hBS.le
      linarith
    have hsnn := sensingSINR_nonneg f G H_SI hR hp hBS.le l (u l)
    rw [sensingRate_def, finiteResourceBound_def]
    rw [Real.logb_le_logb (by norm_num) (by linarith) (by linarith)]
    linarith
  have hU_rate : ∀ j, ulRate f G H_SI (txCovariance S w) p sigmaBS_sq j (b j) ≤
      finiteResourceBound f h G P_D_max P_U_max sigmaBS_sq sigmaD_sq := by
    intro j
    have hbj := (isUnitNormFamily_iff b).mp hb j
    have hcs : ‖inner ℂ (f j) (b j)‖ ^ 2 ≤ ‖f j‖ ^ 2 * ‖b j‖ ^ 2 := by
      have h1 : ‖inner ℂ (f j) (b j)‖ ^ 2 ≤ (‖f j‖ * ‖b j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (f j) (b j)) 2
      linarith [mul_pow ‖f j‖ ‖b j‖ 2]
    have hnum : p j * quadForm (outerProd (f j) (f j)) (b j) ≤ P_U_max * ‖f j‖ ^ 2 := by
      rw [quadForm_outerProd_self]
      rw [hbj, mul_one] at hcs
      exact mul_le_mul (hp_le j) hcs (sq_nonneg _) hPU
    have hden := sigmaBS_le_quadForm_ulInterfCov f G H_SI hR hp sigmaBS_sq j hbj
    have hsinr : ulSINR f G H_SI (txCovariance S w) p sigmaBS_sq j (b j) ≤ B := by
      rw [ulSINR_def]
      have hdiv : (p j * quadForm (outerProd (f j) (f j)) (b j)) /
          quadForm (ulInterfCov f G H_SI (txCovariance S w) p sigmaBS_sq j) (b j) ≤
          (P_U_max * ‖f j‖ ^ 2) / sigmaBS_sq :=
        div_le_div₀ (mul_nonneg hPU (sq_nonneg _)) hnum hBS hden
      have hle : (P_U_max * ‖f j‖ ^ 2) / sigmaBS_sq ≤
          (P_U_max * ∑ j', ‖f j'‖ ^ 2) / sigmaBS_sq :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j' _ => sq_nonneg ‖f j'‖) (Finset.mem_univ j)) hPU) hBS.le
      linarith
    have hunn := ulSINR_nonneg f G H_SI hR hp hBS.le j (b j)
    rw [ulRate_def, finiteResourceBound_def]
    rw [Real.logb_le_logb (by norm_num) (by linarith) (by linarith)]
    linarith
  have hD_rate : ∀ k, dlRate h S w sigmaD_sq k ≤
      finiteResourceBound f h G P_D_max P_U_max sigmaBS_sq sigmaD_sq := by
    intro k
    have hcs : ‖inner ℂ (h k) (w k)‖ ^ 2 ≤ ‖h k‖ ^ 2 * ‖w k‖ ^ 2 := by
      have h1 : ‖inner ℂ (h k) (w k)‖ ^ 2 ≤ (‖h k‖ * ‖w k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (h k) (w k)) 2
      linarith [mul_pow ‖h k‖ ‖w k‖ 2]
    have hnum : ‖inner ℂ (h k) (w k)‖ ^ 2 ≤ P_D_max * ‖h k‖ ^ 2 := by
      calc ‖inner ℂ (h k) (w k)‖ ^ 2 ≤ ‖h k‖ ^ 2 * ‖w k‖ ^ 2 := hcs
        _ ≤ ‖h k‖ ^ 2 * P_D_max := mul_le_mul_of_nonneg_left (norm_sq_dlBeamformer_le hDL k)
            (sq_nonneg _)
        _ = P_D_max * ‖h k‖ ^ 2 := mul_comm _ _
    have hden : sigmaD_sq k ≤ (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) +
        (∑ l, quadForm (S l) (h k)) + sigmaD_sq k := by
      have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ l, quadForm (S l) (h k) :=
        Finset.sum_nonneg fun l _ => quadForm_nonneg_of_posSemidef (hS l) (h k)
      linarith
    have hsinr : dlSINR h S w sigmaD_sq k ≤ B := by
      rw [dlSINR_def]
      have hdiv : ‖inner ℂ (h k) (w k)‖ ^ 2 /
          ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) +
            (∑ l, quadForm (S l) (h k)) + sigmaD_sq k) ≤
          (P_D_max * ‖h k‖ ^ 2) / sigmaD_sq k :=
        div_le_div₀ (mul_nonneg hPD (sq_nonneg _)) hnum (hD k) hden
      have hle : (P_D_max * ‖h k‖ ^ 2) / sigmaD_sq k ≤
          ∑ k', (P_D_max * ‖h k'‖ ^ 2) / sigmaD_sq k' :=
        Finset.single_le_sum (fun k' _ => div_nonneg (mul_nonneg hPD (sq_nonneg ‖h k'‖))
          (hD k').le) (Finset.mem_univ k)
      linarith
    have hdnn := dlSINR_nonneg h hS w (fun i => (hD i).le) k
    rw [dlRate_def, finiteResourceBound_def]
    rw [Real.logb_le_logb (by norm_num) (by linarith) (by linarith)]
    linarith
  rw [weightedSumRate_def]
  have h1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hS_rate l) (hwS l)
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hU_rate j) (hwU j)
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hD_rate k) (hwD k)
  rw [← Finset.sum_mul] at h1 h2 h3
  linarith

/-- Uniform finite-resource upper bound on `weightedSumRate` over all inner-layer feasible tuples
`IsFeasibleInner` under `IsSimplexWeightTriplet`. -/
theorem weightedSumRate_le_finiteResourceBound {N M K J L : ℕ}
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hw : IsSimplexWeightTriplet wS wU wD)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {P_D_max P_U_max sigmaBS_sq : ℝ} (hPD : 0 ≤ P_D_max) (hPU : 0 ≤ P_U_max)
    (hBS : 0 < sigmaBS_sq) {sigmaD_sq : Fin K → ℝ} (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)}
    {p : Fin J → ℝ} (hfeas : IsFeasibleInner P_D_max P_U_max u b S w p) :
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p ≤
      finiteResourceBound f h G P_D_max P_U_max sigmaBS_sq sigmaD_sq := by
  obtain ⟨hwS, hwU, hwD, hsum⟩ := (isSimplexWeightTriplet_iff _ _ _).mp hw
  have hle := weightedSumRate_le_weights_mul_finiteResourceBound
    hwS hwU hwD f h G H_SI hPD hPU hBS hD hfeas
  rwa [hsum, one_mul] at hle

/-- Position-independent uniform finite-resource upper bound on `jointWSR` across all jointly
feasible points `IsFeasibleJoint`. -/
def jointFiniteResourceBound (N M : ℕ) {K J L : ℕ}
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (P_D_max P_U_max sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) : ℝ :=
  Real.logb 2 (1 + (P_D_max * ((M : ℝ) * (N : ℝ) * ∑ l, ‖rhoS l‖ ^ 2)) / sigmaBS_sq +
    (P_U_max * ((M : ℝ) * ∑ j, ‖rhoU j‖ ^ 2)) / sigmaBS_sq +
    ∑ k, (P_D_max * ((N : ℝ) * ‖rhoD k‖ ^ 2)) / sigmaD_sq k)

theorem jointFiniteResourceBound_def (N M : ℕ) {K J L : ℕ}
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (P_D_max P_U_max sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) :
    jointFiniteResourceBound N M rhoD rhoU rhoS P_D_max P_U_max sigmaBS_sq sigmaD_sq =
      Real.logb 2 (1 + (P_D_max * ((M : ℝ) * (N : ℝ) * ∑ l, ‖rhoS l‖ ^ 2)) / sigmaBS_sq +
        (P_U_max * ((M : ℝ) * ∑ j, ‖rhoU j‖ ^ 2)) / sigmaBS_sq +
        ∑ k, (P_D_max * ((N : ℝ) * ‖rhoD k‖ ^ 2)) / sigmaD_sq k) := by
  rfl

private lemma sum_sq_sensingChannel {N M : ℕ} (lam : ℝ) (rhoSl : ℂ)
    (qSl : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) :
    (∑ m, ∑ n, ‖sensingChannel lam rhoSl qSl t r m n‖ ^ 2) =
      (M : ℝ) * (N : ℝ) * ‖rhoSl‖ ^ 2 := by
  have hent : ∀ m n, ‖sensingChannel lam rhoSl qSl t r m n‖ ^ 2 = ‖rhoSl‖ ^ 2 := fun m n => by
    rw [sensingChannel_apply, norm_mul, norm_mul, norm_star, norm_sphericalPhase,
      norm_sphericalPhase, mul_one, mul_one]
  simp_rw [hent, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma norm_sq_ulChannel {M : ℕ} (lam : ℝ) (rhoUj : ℂ)
    (qUj : EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3)) :
    ‖ulChannel lam rhoUj qUj r‖ ^ 2 = (M : ℝ) * ‖rhoUj‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hent : ∀ m, ‖(ulChannel lam rhoUj qUj r).ofLp m‖ ^ 2 = ‖rhoUj‖ ^ 2 := fun m => by
    rw [ulChannel_ofLp_apply, norm_mul, norm_sphericalPhase, mul_one]
  simp_rw [hent, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma norm_sq_dlChannel {N : ℕ} (lam : ℝ) (rhoDk : ℂ)
    (qDk : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖dlChannel lam rhoDk qDk t‖ ^ 2 = (N : ℝ) * ‖rhoDk‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hent : ∀ n, ‖(dlChannel lam rhoDk qDk t).ofLp n‖ ^ 2 = ‖rhoDk‖ ^ 2 := fun n => by
    rw [dlChannel_ofLp_apply, norm_mul, norm_sphericalPhase, mul_one]
  simp_rw [hent, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Uniform finite-resource upper bound on `jointWSR` across ALL `IsFeasibleJoint` tuples,
completely independent of MA positions `t` and `r`. -/
theorem jointWSR_le_finiteResourceBound {N M K J L : ℕ}
    (lam rhoSI : ℝ) (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hw : IsSimplexWeightTriplet wS wU wD)
    {C_t C_r : Set (EuclideanSpace ℝ (Fin 3))} {D P_D_max P_U_max sigmaBS_sq : ℝ}
    (hPD : 0 ≤ P_D_max) (hPU : 0 ≤ P_U_max) (hBS : 0 < sigmaBS_sq)
    {sigmaD_sq : Fin K → ℝ} (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)}
    {p : Fin J → ℝ} {t : Fin N → EuclideanSpace ℝ (Fin 3)} {r : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hfeas : IsFeasibleJoint C_t C_r D P_D_max P_U_max u b S w p t r) :
    jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq u b S w p t r ≤
      jointFiniteResourceBound N M rhoD rhoU rhoS P_D_max P_U_max sigmaBS_sq sigmaD_sq := by
  have hin := ((isFeasibleJoint_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hfeas).1
  have hle := weightedSumRate_le_finiteResourceBound hw
    (fun j => ulChannel lam (rhoU j) (qU j) r)
    (fun k => dlChannel lam (rhoD k) (qD k) t)
    (fun l => sensingChannel lam (rhoS l) (qS l) t r)
    (siChannel lam rhoSI t r) hPD hPU hBS hD hin
  have heq : finiteResourceBound
      (fun j => ulChannel lam (rhoU j) (qU j) r)
      (fun k => dlChannel lam (rhoD k) (qD k) t)
      (fun l => sensingChannel lam (rhoS l) (qS l) t r) P_D_max P_U_max sigmaBS_sq sigmaD_sq =
      jointFiniteResourceBound N M rhoD rhoU rhoS P_D_max P_U_max sigmaBS_sq sigmaD_sq := by
    rw [finiteResourceBound_def, jointFiniteResourceBound_def]
    simp_rw [sum_sq_sensingChannel, norm_sq_ulChannel, norm_sq_dlChannel, ← Finset.mul_sum]
  rw [jointWSR_def]
  exact hle.trans_eq heq

section AOConvergence

variable {N M K J L : ℕ} [NeZero M] [NeZero L]

/-- Monotonicity of the weighted sum-rate sequence `c ↦ WSR(aoSeq ... c)`. -/
theorem monotone_aoSeq_wsr (lam : ℝ) (rhoS : Fin L → ℂ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    {G : Fin L → Matrix (Fin M) (Fin N) ℂ}
    (hG : ∀ l, G l = sensingChannel lam (rhoS l) (qS l) t r)
    (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ)
    {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2) :
    Monotone fun c : ℕ =>
      let x := aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA x₀ c
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  refine monotone_nat_of_le_succ fun c => ?_
  have hc := aoSeq_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA hfeas c
  have hmono := aoStep_mono lam rhoS qS t r hwS hwU hwD f h hG H_SI hBS hD hPD hPU eps C_SCA hc
  exact hmono.1.trans hmono.2

/-- The weighted sum-rate sequence generated by `aoSeq` is monotonically nondecreasing and bounded
above by finite communication resources, hence converges to a finite limit `WSR_star`. -/
theorem tendsto_algorithm2AO_wsr (lam : ℝ) (rhoS : Fin L → ℂ)
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    {G : Fin L → Matrix (Fin M) (Fin N) ℂ}
    (hG : ∀ l, G l = sensingChannel lam (rhoS l) (qS l) t r)
    (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ)
    {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2) :
    ∃ WSR_star : ℝ, Filter.Tendsto (fun c : ℕ =>
      let x := aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA x₀ c
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) Filter.atTop (𝓝 WSR_star) := by
  have hmono := monotone_aoSeq_wsr lam rhoS qS t r hwS hwU hwD f h hG H_SI hBS hD hPD hPU
    eps C_SCA hfeas
  have hbdd : BddAbove (Set.range fun c : ℕ =>
      let x := aoSeq lam qS r wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA x₀ c
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
    refine ⟨((∑ l, wS l) + (∑ j, wU j) + (∑ k, wD k)) *
        finiteResourceBound f h G P_D_max P_U_max sigmaBS_sq sigmaD_sq, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact weightedSumRate_le_weights_mul_finiteResourceBound hwS hwU hwD f h G H_SI hPD.le hPU
      hBS hD (aoSeq_feasible lam qS r hwS hwU hwD f h G H_SI hBS hD hPD hPU eps C_SCA hfeas c)
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- Convergence of the `jointWSR` sequence generated by `aoSeq` for fixed MA positions
`(t, r)`. -/
theorem tendsto_algorithm2AO_jointWSR (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ)
    {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2) :
    ∃ WSR_star : ℝ, Filter.Tendsto (fun c : ℕ =>
      let x := aoSeq lam qS r wS wU wD
        (fun j => ulChannel lam (rhoU j) (qU j) r)
        (fun k => dlChannel lam (rhoD k) (qD k) t)
        (fun l => sensingChannel lam (rhoS l) (qS l) t r)
        (siChannel lam rhoSI t r) sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA x₀ c
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 t r) Filter.atTop (𝓝 WSR_star) := by
  simp_rw [jointWSR_def]
  exact tendsto_algorithm2AO_wsr lam rhoS qS t r hwS hwU hwD _ _ (fun _ => rfl) _
    hBS hD hPD hPU eps C_SCA hfeas

end AOConvergence

end ResourceUpperBound

/-! ### Part 3: Algorithm 3 (Random Position) and Algorithm 5 (Overall Algorithm) -/

section Algorithms3And5

variable {N M K J L : ℕ} [NeZero M] [NeZero L]

/-- Inner-layer AO output computed by `algorithm2AO` for the $i$-th candidate MA position pair
`(posCand i).1, (posCand i).2`. -/
def rpCandidateOut {Γ : ℕ} (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) (i : Fin Γ) : AOVars N M K J L :=
  let t := (posCand i).1
  let r := (posCand i).2
  algorithm2AO lam qS r wS wU wD
    (fun j => ulChannel lam (rhoU j) (qU j) r) (fun k => dlChannel lam (rhoD k) (qD k) t)
    (fun l => sensingChannel lam (rhoS l) (qS l) t r) (siChannel lam rhoSI t r)
    sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA eps_tilde C_tilde x₀

theorem rpCandidateOut_def {Γ : ℕ} (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) (i : Fin Γ) :
    rpCandidateOut lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i =
      let t := (posCand i).1
      let r := (posCand i).2
      algorithm2AO lam qS r wS wU wD
        (fun j => ulChannel lam (rhoU j) (qU j) r) (fun k => dlChannel lam (rhoD k) (qD k) t)
        (fun l => sensingChannel lam (rhoS l) (qS l) t r) (siChannel lam rhoSI t r)
        sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA eps_tilde C_tilde x₀ := by
  rfl

/-- Joint WSR achieved on candidate MA position pair `i` after `algorithm2AO`. -/
def rpCandidateWSR {Γ : ℕ} (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) (i : Fin Γ) : ℝ :=
  let out := rpCandidateOut lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i
  jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 (posCand i).1 (posCand i).2

theorem rpCandidateWSR_def {Γ : ℕ} (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) (i : Fin Γ) :
    rpCandidateWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i =
      let out := rpCandidateOut lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 (posCand i).1 (posCand i).2 := by
  rfl

private def maxFinIdx {Γ : ℕ} [NeZero Γ] (val : Fin Γ → ℝ) : Fin Γ :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin Γ)) val Finset.univ_nonempty)

private lemma maxFinIdx_spec {Γ : ℕ} [NeZero Γ] (val : Fin Γ → ℝ) (i : Fin Γ) :
    val i ≤ val (maxFinIdx val) :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (Fin Γ)) val Finset.univ_nonempty)).2
    i (Finset.mem_univ i)

/-- Selected candidate index $i^* \in \{0, \ldots, \Gamma - 1\}$ maximizing `rpCandidateWSR`. -/
def rpBestIdx {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) : Fin Γ :=
  maxFinIdx (rpCandidateWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀)

private lemma rpBestIdx_spec {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) (i : Fin Γ) :
    rpCandidateWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i ≤
      rpCandidateWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
        (rpBestIdx lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
          P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀) :=
  maxFinIdx_spec _ i

/-- Candidate-selection random position solver evaluating `algorithm2AO` over all `Γ` candidate
MA position pairs and returning `((u*, b*, S*, w*, p*), t*, r*)`. -/
def algorithm3RP {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) :
    AOVars N M K J L × (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)) :=
  let iStar := rpBestIdx lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
  (rpCandidateOut lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ iStar,
    (posCand iStar).1, (posCand iStar).2)

theorem algorithm3RP_def {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) :
    algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ =
      let iStar := rpBestIdx lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
      (rpCandidateOut lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ iStar,
        (posCand iStar).1, (posCand iStar).2) := by
  rfl

/-- Full joint feasibility (C1--C7) of `algorithm3RP`. -/
theorem algorithm3RP_feasible {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {C_t C_r : Set (EuclideanSpace ℝ (Fin 3))} {D P_D_max P_U_max : ℝ}
    (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (C_tilde : ℕ)
    {posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3))}
    (htCand : ∀ i, IsFeasiblePositionArray C_t D (posCand i).1)
    (hrCand : ∀ i, IsFeasiblePositionArray C_r D (posCand i).2)
    {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2) :
    let out := algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
    IsFeasibleJoint C_t C_r D P_D_max P_U_max
      out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2 out.2.1 out.2.2 := by
  set iStar := rpBestIdx lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
  have hin := algorithm2AO_feasible lam qS (posCand iStar).2 hwS hwU hwD
    (fun j => ulChannel lam (rhoU j) (qU j) (posCand iStar).2)
    (fun k => dlChannel lam (rhoD k) (qD k) (posCand iStar).1)
    (fun l => sensingChannel lam (rhoS l) (qS l) (posCand iStar).1 (posCand iStar).2)
    (siChannel lam rhoSI (posCand iStar).1 (posCand iStar).2)
    hBS hD hPD hPU eps C_SCA eps_tilde C_tilde hfeas
  exact (isFeasibleJoint_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hin, htCand iStar, hrCand iStar⟩

/-- `algorithm3RP` achieves `jointWSR` at least as large as every candidate's `algorithm2AO`
output. -/
theorem algorithm3RP_optimal_over_candidates {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L) (i : Fin Γ) :
    let out := algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
    rpCandidateWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i ≤
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2 out.2.1 out.2.2 :=
  rpBestIdx_spec lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i

/-- `algorithm3RP` achieves `jointWSR` at least as large as the initial inner variables on every
candidate MA position pair. -/
theorem algorithm3RP_ge_initial {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2)
    (i : Fin Γ) :
    let out := algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
    jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2 (posCand i).1 (posCand i).2 ≤
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2 out.2.1 out.2.2 := by
  have h1 : jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2 (posCand i).1 (posCand i).2 ≤
      rpCandidateWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i := by
    rw [jointWSR_def, rpCandidateWSR_def, jointWSR_def, rpCandidateOut_def]
    exact algorithm2AO_mono lam rhoS qS (posCand i).1 (posCand i).2 hwS hwU hwD _ _
      (fun _ => rfl) _ hBS hD hPD hPU eps C_SCA eps_tilde C_tilde hfeas
  exact h1.trans (algorithm3RP_optimal_over_candidates lam rhoSI rhoD rhoU rhoS qD qU qS
    wS wU wD sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i)

/-- Overall joint optimization solver: runs `algorithm3RP`, applies `apmAlgorithm4` to
`(tInit, rInit, tOpt, rOpt)`, and co-permutes `(u*, b*, S*, w*)` by
`(greedyAPMPerm tInit tOpt, greedyAPMPerm rInit rOpt)`. -/
def algorithm5Overall {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L)
    (tInit : Fin N → EuclideanSpace ℝ (Fin 3)) (rInit : Fin M → EuclideanSpace ℝ (Fin 3)) :
    AOVars N M K J L × (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)) :=
  let rp := algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
  let dest := apmAlgorithm4 tInit rInit rp.2.1 rp.2.2
  let pi_t := greedyAPMPerm tInit rp.2.1
  let pi_r := greedyAPMPerm rInit rp.2.2
  ((fun l => permPortVec pi_r (rp.1.1 l),
    fun j => permPortVec pi_r (rp.1.2.1 j),
    fun l => (rp.1.2.2.1 l).submatrix pi_t pi_t,
    fun k => permPortVec pi_t (rp.1.2.2.2.1 k),
    rp.1.2.2.2.2),
   dest.1, dest.2)

theorem algorithm5Overall_def {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L)
    (tInit : Fin N → EuclideanSpace ℝ (Fin 3)) (rInit : Fin M → EuclideanSpace ℝ (Fin 3)) :
    algorithm5Overall lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ tInit rInit =
      let rp := algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
      let dest := apmAlgorithm4 tInit rInit rp.2.1 rp.2.2
      let pi_t := greedyAPMPerm tInit rp.2.1
      let pi_r := greedyAPMPerm rInit rp.2.2
      ((fun l => permPortVec pi_r (rp.1.1 l),
        fun j => permPortVec pi_r (rp.1.2.1 j),
        fun l => (rp.1.2.2.1 l).submatrix pi_t pi_t,
        fun k => permPortVec pi_t (rp.1.2.2.2.1 k),
        rp.1.2.2.2.2),
       dest.1, dest.2) := by
  rfl

/-- Full joint feasibility (C1--C7) of `algorithm5Overall`. -/
theorem algorithm5Overall_feasible {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3))
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {C_t C_r : Set (EuclideanSpace ℝ (Fin 3))} {D P_D_max P_U_max : ℝ}
    (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C_SCA : ℕ) (eps_tilde : ℝ) (C_tilde : ℕ)
    {posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3))}
    (htCand : ∀ i, IsFeasiblePositionArray C_t D (posCand i).1)
    (hrCand : ∀ i, IsFeasiblePositionArray C_r D (posCand i).2)
    {x₀ : AOVars N M K J L}
    (hfeas : IsFeasibleInner P_D_max P_U_max x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2.1 x₀.2.2.2.2)
    (tInit : Fin N → EuclideanSpace ℝ (Fin 3)) (rInit : Fin M → EuclideanSpace ℝ (Fin 3)) :
    let out := algorithm5Overall lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ tInit rInit
    IsFeasibleJoint C_t C_r D P_D_max P_U_max
      out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2 out.2.1 out.2.2 := by
  have hrp := algorithm3RP_feasible lam rhoSI rhoD rhoU rhoS qD qU qS hwS hwU hwD hBS hD
    hPD hPU eps C_SCA eps_tilde C_tilde htCand hrCand hfeas
  dsimp only [algorithm5Overall]
  rw [apmAlgorithm4_fst, apmAlgorithm4_snd, greedyAPMDest_eq_comp_perm,
    greedyAPMDest_eq_comp_perm]
  exact isFeasibleJoint_comp_perm hrp _ _

/-- `algorithm5Overall` attains the exact same `jointWSR` as `algorithm3RP`. -/
theorem algorithm5Overall_wsr_eq_rp {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L)
    (tInit : Fin N → EuclideanSpace ℝ (Fin 3)) (rInit : Fin M → EuclideanSpace ℝ (Fin 3)) :
    let rp := algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
    let out := algorithm5Overall lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ tInit rInit
    jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2 out.2.1 out.2.2 =
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        rp.1.1 rp.1.2.1 rp.1.2.2.1 rp.1.2.2.2.1 rp.1.2.2.2.2 rp.2.1 rp.2.2 := by
  dsimp only [algorithm5Overall]
  exact jointWSR_apmAlgorithm4 lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    _ _ _ _ _ tInit _ rInit _

/-- `algorithm5Overall` achieves `jointWSR` at least as large as every candidate's `algorithm2AO`
output. -/
theorem algorithm5Overall_optimal_over_candidates {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L)
    (tInit : Fin N → EuclideanSpace ℝ (Fin 3)) (rInit : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin Γ) :
    let out := algorithm5Overall lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ tInit rInit
    rpCandidateWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i ≤
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2 out.2.1 out.2.2 := by
  exact (algorithm3RP_optimal_over_candidates lam rhoSI rhoD rhoU rhoS qD qU qS
    wS wU wD sigmaBS_sq sigmaD_sq P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ i).trans_eq
    (algorithm5Overall_wsr_eq_rp lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ tInit rInit).symm

/-- `algorithm5Overall` achieves the greedy APM destination arrays and permutation-matched
movement distances for both transmit and receive MAs. -/
theorem algorithm5Overall_movementDist {Γ : ℕ} [NeZero Γ] (lam rhoSI : ℝ)
    (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
    (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ) (P_D_max P_U_max eps : ℝ) (C_SCA : ℕ)
    (eps_tilde : ℝ) (C_tilde : ℕ)
    (posCand : Fin Γ → (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)))
    (x₀ : AOVars N M K J L)
    (tInit : Fin N → EuclideanSpace ℝ (Fin 3)) (rInit : Fin M → EuclideanSpace ℝ (Fin 3)) :
    let rp := algorithm3RP lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀
    let out := algorithm5Overall lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
      P_D_max P_U_max eps C_SCA eps_tilde C_tilde posCand x₀ tInit rInit
    totalMovementDist tInit out.2.1 = permMovementDist tInit rp.2.1 (greedyAPMPerm tInit rp.2.1) ∧
      totalMovementDist rInit out.2.2 =
        permMovementDist rInit rp.2.2 (greedyAPMPerm rInit rp.2.2) := by
  dsimp only [algorithm5Overall]
  simp only [apmAlgorithm4_fst, apmAlgorithm4_snd, greedyAPMDest_eq_comp_perm, permMovementDist_def]
  exact ⟨trivial, trivial⟩

end Algorithms3And5

/-! ### Part 4: Computational Complexity Expressions (Section III-E) -/

section ComplexityAnalysis

/-- Per-iteration receive-beamforming complexity term $(L + J) M^3$. -/
def receiveBeamformingCost (M J L : ℕ) : ℝ :=
  ((L : ℝ) + (J : ℝ)) * (M : ℝ) ^ 3

theorem receiveBeamformingCost_def (M J L : ℕ) :
    receiveBeamformingCost M J L = ((L : ℝ) + (J : ℝ)) * (M : ℝ) ^ 3 := by
  rfl

/-- Successive convex approximation complexity term $C_{\mathrm{SCA}} ((L + K) N^{3.5} +
J^{3.5})$. -/
def scaStepCost (N K J L C_SCA : ℕ) : ℝ :=
  (C_SCA : ℝ) * (((L : ℝ) + (K : ℝ)) * (N : ℝ) ^ (7 / 2 : ℝ) + (J : ℝ) ^ (7 / 2 : ℝ))

theorem scaStepCost_def (N K J L C_SCA : ℕ) :
    scaStepCost N K J L C_SCA =
      (C_SCA : ℝ) * (((L : ℝ) + (K : ℝ)) * (N : ℝ) ^ (7 / 2 : ℝ) + (J : ℝ) ^ (7 / 2 : ℝ)) := by
  rfl

/-- Alternating optimization complexity term
$o_1 = \widetilde{C}_{\mathrm{AO}} ((L + J) M^3 + C_{\mathrm{SCA}}((L + K) N^{3.5} + J^{3.5}))$.
-/
def aoCost (N M K J L C_SCA C_tilde : ℕ) : ℝ :=
  (C_tilde : ℝ) * (receiveBeamformingCost M J L + scaStepCost N K J L C_SCA)

theorem aoCost_def (N M K J L C_SCA C_tilde : ℕ) :
    aoCost N M K J L C_SCA C_tilde =
      (C_tilde : ℝ) * (receiveBeamformingCost M J L + scaStepCost N K J L C_SCA) := by
  rfl

/-- Antenna position matching complexity term $o_2 = \frac{1}{2}(N(N + 1) + M(M + 1))$. -/
def apmCost (N M : ℕ) : ℝ :=
  ((N : ℝ) * ((N : ℝ) + 1) + (M : ℝ) * ((M : ℝ) + 1)) / 2

theorem apmCost_def (N M : ℕ) :
    apmCost N M = ((N : ℝ) * ((N : ℝ) + 1) + (M : ℝ) * ((M : ℝ) + 1)) / 2 := by
  rfl

/-- Overall random-position plus APM complexity term $\Gamma o_1 + o_2$. -/
def overallCost (N M K J L C_SCA C_tilde Γ : ℕ) : ℝ :=
  (Γ : ℝ) * aoCost N M K J L C_SCA C_tilde + apmCost N M

theorem overallCost_def (N M K J L C_SCA C_tilde Γ : ℕ) :
    overallCost N M K J L C_SCA C_tilde Γ =
      (Γ : ℝ) * aoCost N M K J L C_SCA C_tilde + apmCost N M := by
  rfl

private lemma nat_half_mul_succ (n : ℕ) :
    ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have hdvd : 2 ∣ n * (n + 1) := Even.two_dvd (Nat.even_mul_succ_self n)
  have hcast : ((2 * (n * (n + 1) / 2) : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
    rw [Nat.mul_div_cancel' hdvd]
  push_cast at hcast
  linarith

/-- Exact agreement between the greedy APM path-weight evaluation count `apmAlgorithm4_eval_count`
and the asymptotic term `apmCost N M` ($o_2$). -/
theorem apmAlgorithm4_eval_count_eq_o2 {N M : ℕ}
    (tInit tOpt : Fin N → EuclideanSpace ℝ (Fin 3))
    (rInit rOpt : Fin M → EuclideanSpace ℝ (Fin 3)) :
    (((∑ i : Fin N, (apmAvailableSet tInit tOpt i.val).card) +
        (∑ m : Fin M, (apmAvailableSet rInit rOpt m.val).card) : ℕ) : ℝ) =
      apmCost N M := by
  rw [apmAlgorithm4_eval_count, Nat.cast_add, nat_half_mul_succ, nat_half_mul_succ,
    apmCost_def, add_div]

theorem receiveBeamformingCost_nonneg (M J L : ℕ) : 0 ≤ receiveBeamformingCost M J L := by
  rw [receiveBeamformingCost_def]; positivity

theorem scaStepCost_nonneg (N K J L C_SCA : ℕ) : 0 ≤ scaStepCost N K J L C_SCA := by
  rw [scaStepCost_def]
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem aoCost_nonneg (N M K J L C_SCA C_tilde : ℕ) :
    0 ≤ aoCost N M K J L C_SCA C_tilde := by
  rw [aoCost_def]
  exact mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (receiveBeamformingCost_nonneg M J L) (scaStepCost_nonneg N K J L C_SCA))

theorem apmCost_nonneg (N M : ℕ) : 0 ≤ apmCost N M := by
  rw [apmCost_def]; positivity

theorem overallCost_nonneg (N M K J L C_SCA C_tilde Γ : ℕ) :
    0 ≤ overallCost N M K J L C_SCA C_tilde Γ := by
  rw [overallCost_def]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (aoCost_nonneg N M K J L C_SCA C_tilde))
    (apmCost_nonneg N M)

theorem overallCost_mono_gamma (N M K J L C_SCA C_tilde : ℕ) {Γ₁ Γ₂ : ℕ} (hΓ : Γ₁ ≤ Γ₂) :
    overallCost N M K J L C_SCA C_tilde Γ₁ ≤ overallCost N M K J L C_SCA C_tilde Γ₂ := by
  rw [overallCost_def, overallCost_def]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hΓ)
    (aoCost_nonneg N M K J L C_SCA C_tilde)) le_rfl

theorem aoCost_mono_C_tilde (N M K J L C_SCA : ℕ) {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) :
    aoCost N M K J L C_SCA C₁ ≤ aoCost N M K J L C_SCA C₂ := by
  rw [aoCost_def, aoCost_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC)
    (add_nonneg (receiveBeamformingCost_nonneg M J L) (scaStepCost_nonneg N K J L C_SCA))

theorem scaStepCost_mono_C_SCA (N K J L : ℕ) {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) :
    scaStepCost N K J L C₁ ≤ scaStepCost N K J L C₂ := by
  rw [scaStepCost_def, scaStepCost_def]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (add_nonneg ?_ ?_)
  · exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem overallCost_mono_antennas {N₁ N₂ M₁ M₂ K J L C_SCA C_tilde Γ : ℕ}
    (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    overallCost N₁ M₁ K J L C_SCA C_tilde Γ ≤ overallCost N₂ M₂ K J L C_SCA C_tilde Γ := by
  have hrb : receiveBeamformingCost M₁ J L ≤ receiveBeamformingCost M₂ J L := by
    rw [receiveBeamformingCost_def, receiveBeamformingCost_def]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hM) 3) (by positivity)
  have hsca : scaStepCost N₁ K J L C_SCA ≤ scaStepCost N₂ K J L C_SCA := by
    rw [scaStepCost_def, scaStepCost_def]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ ?_) le_rfl)
      (Nat.cast_nonneg _)
    · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) (by norm_num)
    · positivity
  have hao : aoCost N₁ M₁ K J L C_SCA C_tilde ≤ aoCost N₂ M₂ K J L C_SCA C_tilde := by
    rw [aoCost_def, aoCost_def]
    exact mul_le_mul_of_nonneg_left (add_le_add hrb hsca) (Nat.cast_nonneg _)
  have hapm : apmCost N₁ M₁ ≤ apmCost N₂ M₂ := by
    rw [apmCost_def, apmCost_def]
    have hN' : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
    have hM' : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM
    nlinarith
  rw [overallCost_def, overallCost_def]
  exact add_le_add (mul_le_mul_of_nonneg_left hao (Nat.cast_nonneg _)) hapm

end ComplexityAnalysis

end

end Papers.arxiv_2412_19470
