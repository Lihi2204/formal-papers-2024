module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.PSDSolver
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# PSD Hessian Bound, Counterexample/Repair for Lemma 4.4, and Geometric Energy Contraction

Counterexample to the literal formulation of Lemma 4.4, sharp repaired
bounds for the energy-gradient inequality (4.9) and second-variation bound (4.10), and the
one-step and $n$-step geometric energy contraction estimates of Theorem 4.6 under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2401_16316.psdUpperConst`, `Papers.arxiv_2401_16316.psdSecondVarConst`,
  `Papers.arxiv_2401_16316.psdContractionRate`: constants $C_{\mathrm{UB}}$,
  $C_{\mathrm{D2}}$, and $1 - (2 C_{\mathrm{UB}} C_{\mathrm{D2}})^{-1}$.
- `Papers.arxiv_2401_16316.lemma4_literal_counterexample`: explicit $2 \times 2$ counterexample
  showing that Lemma 4.4 cannot hold without assuming strict separation along the line segment
  $[\phi^{(n)}, \phi^{(n+1)}]$ (i.e., at $\phi^{(n+1)}$ as well as $\phi^{(n)}$).
- `Papers.arxiv_2401_16316.psdEnergy_sub_le_dualNorm_sq`,
  `Papers.arxiv_2401_16316.abs_psdSecondVar_le`,
  `Papers.arxiv_2401_16316.abs_floryHugginsDeriv_le_of_sep`: repaired Lemma 4.4 estimates.
- `Papers.arxiv_2401_16316.psd_oneStep_contraction`,
  `Papers.arxiv_2401_16316.psd_energy_convergence`: geometric energy contraction (Theorem 4.6).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Section 4:
  `\label{lem:lemma5}`, `\label{error-contraction}`.

## Formalization notes

- Lemma 4.4 in `psd_final.tex` (lines 738--758) assumes strict
  separation $1 \pm \phi^{(n)} \ge \epsilon_0 / 4$ only at iterate $\phi^{(n)}$, yet asserts
  $|\delta_{\phi\phi} J_h(\theta^n)(d_n, d_n)| \le C_{\mathrm{D2}} \|d_n\|_{A_h}^2$ for any
  $\theta^n$ on the segment $[\phi^{(n)}, \phi^{(n+1)}]$; `lemma4_literal_counterexample` shows
  this fails even under $2 \le \theta_0 \le 4$ ($\theta_0 = 3$, $\varepsilon = 1$,
  $\Delta t = 1/1024$, $\epsilon_0 = 1/8$) on a $2 \times 2$ grid because $\phi^{(1)}$ can
  approach $\pm 1$ exponentially closely in one step. Theorem 4.6 assumes separation for all
  iterates, which restores separation along the segment and repairs Lemma 4.4.
- Equation (4.10)'s proof (`\label{a priori-2}`, line 803) writes $\|\ln((1+\phi)/(1-\phi))\|_\infty
  \le \ln(4 \epsilon_0^{-1})$, whereas $1 \pm \phi < 2$ and $1 \pm \phi \ge \epsilon_0 / 4$
  give the sharp bound $\ln(8 \epsilon_0^{-1})$ proved in `abs_floryHugginsDeriv_le_of_sep`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open Finset

/-- Upper constant $C_{\mathrm{UB}} = C_{\mathrm{LB}}^{-1} =
\max\{2, \varepsilon^{-1} \Delta t^{1/2}\}$. -/
def psdUpperConst (ε dt : ℝ) : ℝ :=
  max 2 (ε⁻¹ * Real.sqrt dt)

lemma psdUpperConst_def (ε dt : ℝ) :
    psdUpperConst ε dt = max 2 (ε⁻¹ * Real.sqrt dt) := by
  unfold psdUpperConst; rfl

lemma two_le_psdUpperConst (ε dt : ℝ) :
    2 ≤ psdUpperConst ε dt := by
  rw [psdUpperConst_def]
  exact le_max_left _ _

lemma psdUpperConst_eq_inv_lowerConst {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt) :
    psdUpperConst ε dt = (psdLowerConst ε dt)⁻¹ := by
  rw [psdUpperConst_def, psdLowerConst_def]
  have h1 : (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
  have h2 : ε⁻¹ * Real.sqrt dt = (ε * (Real.sqrt dt)⁻¹)⁻¹ := by
    rw [mul_inv, inv_inv, mul_comm]
  conv_lhs => rw [h1, h2]
  have hpos1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos2 : 0 < ε * (Real.sqrt dt)⁻¹ :=
    mul_pos hε (inv_pos.mpr (Real.sqrt_pos.mpr hdt))
  rcases le_total (1 / 2 : ℝ) (ε * (Real.sqrt dt)⁻¹) with hle | hle
  · have hinv : (ε * (Real.sqrt dt)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ hpos1 hle
    rw [min_eq_left hle, max_eq_left hinv]
  · have hinv : (1 / 2 : ℝ)⁻¹ ≤ (ε * (Real.sqrt dt)⁻¹)⁻¹ :=
      inv_anti₀ hpos2 hle
    rw [min_eq_right hle, max_eq_right hinv]

/-- Second-variation bound constant $C_{\mathrm{D2}} =
1 + 4 \epsilon_0^{-1} \varepsilon^{-1} \Delta t^{1/2}$. -/
def psdSecondVarConst (ε₀ ε dt : ℝ) : ℝ :=
  1 + 4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt

lemma psdSecondVarConst_def (ε₀ ε dt : ℝ) :
    psdSecondVarConst ε₀ ε dt = 1 + 4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt := by
  unfold psdSecondVarConst; rfl

lemma one_lt_psdSecondVarConst {ε₀ ε dt : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε) (hdt : 0 < dt) :
    1 < psdSecondVarConst ε₀ ε dt := by
  rw [psdSecondVarConst_def]
  have hterm : 0 < 4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt := by positivity
  linarith

/-- One-step energy contraction factor $1 - (2 C_{\mathrm{UB}} C_{\mathrm{D2}})^{-1}$. -/
def psdContractionRate (ε₀ ε dt : ℝ) : ℝ :=
  1 - 1 / (2 * psdUpperConst ε dt * psdSecondVarConst ε₀ ε dt)

lemma psdContractionRate_def (ε₀ ε dt : ℝ) :
    psdContractionRate ε₀ ε dt =
      1 - 1 / (2 * psdUpperConst ε dt * psdSecondVarConst ε₀ ε dt) := by
  unfold psdContractionRate; rfl

lemma psdContractionRate_pos_and_lt_one {ε₀ ε dt : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hdt : 0 < dt) :
    0 < psdContractionRate ε₀ ε dt ∧ psdContractionRate ε₀ ε dt < 1 := by
  rw [psdContractionRate_def]
  have hub : 2 ≤ psdUpperConst ε dt := two_le_psdUpperConst ε dt
  have hd2 : 1 < psdSecondVarConst ε₀ ε dt := one_lt_psdSecondVarConst hε₀ hε hdt
  have hprod : 4 < 2 * psdUpperConst ε dt * psdSecondVarConst ε₀ ε dt := by nlinarith
  have hdiv_pos : 0 < 1 / (2 * psdUpperConst ε dt * psdSecondVarConst ε₀ ε dt) :=
    one_div_pos.mpr (by linarith)
  have hdiv_lt : 1 / (2 * psdUpperConst ε dt * psdSecondVarConst ε₀ ε dt) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Sharp logarithmic derivative bound $|\ln((1+s)/(1-s))| \le \ln(8\epsilon_0^{-1})$ under
separation $1 \pm s \ge \epsilon_0 / 4$. -/
lemma abs_floryHugginsDeriv_le_of_sep {s ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hs1 : ε₀ / 4 ≤ 1 + s) (hs2 : ε₀ / 4 ≤ 1 - s) :
    |floryHugginsDeriv s| ≤ Real.log (8 * ε₀⁻¹) := by
  have hp1 : 0 < 1 + s := by linarith
  have hp2 : 0 < 1 - s := by linarith
  have hl1 : 1 + s ≤ 2 := by linarith
  have hl2 : 1 - s ≤ 2 := by linarith
  have hr1 : (1 + s) / (1 - s) ≤ 8 * ε₀⁻¹ := by
    rw [div_le_iff₀ hp2]
    have hinv : ε₀ * ε₀⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hε₀)
    nlinarith
  have hr2 : (1 - s) / (1 + s) ≤ 8 * ε₀⁻¹ := by
    rw [div_le_iff₀ hp1]
    have hinv : ε₀ * ε₀⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hε₀)
    nlinarith
  have hle1 : floryHugginsDeriv s ≤ Real.log (8 * ε₀⁻¹) := by
    rw [floryHugginsDeriv_def, ← Real.log_div (ne_of_gt hp1) (ne_of_gt hp2)]
    exact Real.log_le_log (div_pos hp1 hp2) hr1
  have hle2 : -floryHugginsDeriv s ≤ Real.log (8 * ε₀⁻¹) := by
    rw [floryHugginsDeriv_def, neg_sub, ← Real.log_div (ne_of_gt hp2) (ne_of_gt hp1)]
    exact Real.log_le_log (div_pos hp2 hp1) hr2
  exact abs_le.mpr ⟨by linarith, hle1⟩

/-- Repaired Lemma 4.4 (first estimate): for any admissible $u$ and critical point $\phi$ with
$|u_p|, |\phi_p| < 1$, $J_h(u) - J_h(\phi) \le \langle \delta_\phi J_h(u), u - \phi \rangle \le
C_{\mathrm{UB}} \|\delta_\phi J_h(u)\|_*^2$. -/
theorem psdEnergy_sub_le_dualNorm_sq {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) {uPrev u φ : GridFun N} (huW : inAdmissibleSet uPrev u)
    (hφW : inAdmissibleSet uPrev φ) (hu : ∀ p, |u p| < 1) (hφ : ∀ p, |φ p| < 1)
    (hcrit : ∀ v : MeanZeroGrid N, psdFirstVar θ₀ ε dt uPrev φ v.1 = 0) :
    psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ ≤
      psdFirstVar θ₀ ε dt uPrev u (u - φ) ∧
    psdFirstVar θ₀ ε dt uPrev u (u - φ) ≤
      psdUpperConst ε dt * (psdDualNorm θ₀ ε dt uPrev u) ^ 2 := by
  have hconv := psdEnergy_sub_ge_firstVar (θ₀ := θ₀) (ε := ε) (le_of_lt hdt) hφW huW
    (fun p ↦ le_of_lt (hφ p)) hu
  have hneg_var : psdFirstVar θ₀ ε dt uPrev u (φ - u) =
      -psdFirstVar θ₀ ε dt uPrev u (u - φ) := by
    have hdiff : φ - u = (-1 : ℝ) • (u - φ) := by ext p; simp
    rw [hdiff, psdFirstVar_def, psdFirstVar_def, cellInner_smul_right, cellInner_smul_right,
      cellInner_smul_right, edgeInner_grad_smul_right]
    ring
  have h1 : psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ ≤
      psdFirstVar θ₀ ε dt uPrev u (u - φ) := by linarith
  refine ⟨h1, ?_⟩
  have hmean : gridMean (u - φ) = 0 := by
    have heq : u - φ = (u - uPrev) - (φ - uPrev) := by ext p; simp
    rw [heq, gridMean_sub, (inAdmissibleSet_iff _ _).mp huW,
      (inAdmissibleSet_iff _ _).mp hφW, sub_self]
  let w : MeanZeroGrid N := ⟨u - φ, (mem_meanZeroGrid_iff _).mpr hmean⟩
  have hlb := psdFirstVar_sub_mul_ge_precondNorm (le_of_lt hε) hdt θ₀ uPrev hmean hu hφ
  have hw_crit : psdFirstVar θ₀ ε dt uPrev φ w.1 = 0 := hcrit w
  have hlb' : psdLowerConst ε dt * (precondNorm ε dt w) ^ 2 ≤
      psdFirstVar θ₀ ε dt uPrev u (u - φ) := by
    change _ ≤ _ at hlb
    linarith [show psdFirstVar θ₀ ε dt uPrev φ (u - φ) = 0 from hw_crit]
  have hcs := abs_psdFirstVar_le_psdDualNorm hdt θ₀ ε uPrev u w
  have hle_cs : psdFirstVar θ₀ ε dt uPrev u (u - φ) ≤
      psdDualNorm θ₀ ε dt uPrev u * precondNorm ε dt w :=
    le_trans (le_abs_self _) hcs
  have hc_pos : 0 < psdLowerConst ε dt := psdLowerConst_pos hε hdt
  have hsq : 0 ≤ (psdLowerConst ε dt * precondNorm ε dt w - psdDualNorm θ₀ ε dt uPrev u) ^ 2 :=
    sq_nonneg _
  have hyoung : 2 * (psdDualNorm θ₀ ε dt uPrev u * precondNorm ε dt w) ≤
      (psdLowerConst ε dt)⁻¹ * (psdDualNorm θ₀ ε dt uPrev u) ^ 2 +
        psdLowerConst ε dt * (precondNorm ε dt w) ^ 2 := by
    let a := psdDualNorm θ₀ ε dt uPrev u
    let b := precondNorm ε dt w
    let c := psdLowerConst ε dt
    have hmul : 2 * c * (a * b) ≤ a ^ 2 + c ^ 2 * b ^ 2 := by
      dsimp [a, b, c]; linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hc_pos))
    have hcancel : c⁻¹ * c = 1 := inv_mul_cancel₀ (ne_of_gt hc_pos)
    have hlhs : c⁻¹ * (2 * c * (a * b)) = 2 * (a * b) := by
      calc c⁻¹ * (2 * c * (a * b)) = 2 * (c⁻¹ * c) * (a * b) := by ring
        _ = 2 * (a * b) := by rw [hcancel]; ring
    have hrhs : c⁻¹ * (a ^ 2 + c ^ 2 * b ^ 2) = c⁻¹ * a ^ 2 + c * b ^ 2 := by
      calc c⁻¹ * (a ^ 2 + c ^ 2 * b ^ 2) = c⁻¹ * a ^ 2 + (c⁻¹ * c) * c * b ^ 2 := by ring
        _ = c⁻¹ * a ^ 2 + c * b ^ 2 := by rw [hcancel]; ring
    dsimp [a, b, c] at hlhs hrhs hdiv
    linarith
  rw [psdUpperConst_eq_inv_lowerConst hε hdt]
  linarith

/-- Repaired Lemma 4.4 (second estimate): under pointwise separation $1 \pm \theta_p \ge
\epsilon_0 / 4$, $|\delta_{\phi\phi} J_h(\theta)(v, v)| \le C_{\mathrm{D2}} \|v\|_{A_h}^2$ for
any $v \in \mathring{\mathcal{C}}_{\mathrm{per}}$. -/
theorem abs_psdSecondVar_le {N : ℕ} [NeZero N] {ε dt ε₀ : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hε₀ : 0 < ε₀) {θ : GridFun N} (hsep : ∀ p, ε₀ / 4 ≤ 1 + θ p ∧ ε₀ / 4 ≤ 1 - θ p)
    (v : MeanZeroGrid N) :
    |psdSecondVar ε dt θ v.1 v.1| ≤ psdSecondVarConst ε₀ ε dt * (precondNorm ε dt v) ^ 2 := by
  have hθ_bnd : ∀ p, |θ p| < 1 := fun p ↦
    abs_lt.mpr ⟨by linarith [(hsep p).1], by linarith [(hsep p).2]⟩
  have hnn : 0 ≤ psdSecondVar ε dt θ v.1 v.1 := psdSecondVar_nonneg (le_of_lt hdt) hθ_bnd v
  rw [abs_of_nonneg hnn]
  have h1 : cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero v.1)).1 v.1 =
      hMinusOneInner v v := by
    have hv : toMeanZero v.1 = v :=
      Subtype.ext (toMeanZero_val_of_mean_zero ((mem_meanZeroGrid_iff v.1).mp v.2))
    rw [hv, cellInner_comm, ← hMinusOneInner_eq_cellInner]
  have h2 : cellInner (fun p ↦ floryHugginsSecondDeriv (θ p) * v.1 p) v.1 ≤
      (8 * ε₀⁻¹) * (l2Norm v.1) ^ 2 := by
    rw [sq_l2Norm, cellInner_def, cellInner_def]
    calc (meshSize N) ^ 2 * ∑ p : GridIdx N, floryHugginsSecondDeriv (θ p) * v.1 p * v.1 p
        ≤ (meshSize N) ^ 2 * ∑ p : GridIdx N, (8 * ε₀⁻¹) * (v.1 p * v.1 p) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
          have hsd := floryHugginsSecondDeriv_le_eight_inv hε₀ (hsep p).1 (hsep p).2
          have hsq := mul_self_nonneg (v.1 p)
          calc floryHugginsSecondDeriv (θ p) * v.1 p * v.1 p
              = floryHugginsSecondDeriv (θ p) * (v.1 p * v.1 p) := by ring
            _ ≤ (8 * ε₀⁻¹) * (v.1 p * v.1 p) := mul_le_mul_of_nonneg_right hsd hsq
      _ = (8 * ε₀⁻¹) * ((meshSize N) ^ 2 * ∑ p : GridIdx N, v.1 p * v.1 p) := by
          rw [← Finset.mul_sum]; ring
  have hamgm : 2 * ε * Real.sqrt dt * (l2Norm v.1) ^ 2 ≤
      hMinusOneInner v v + ε ^ 2 * dt * (gradNorm v.1) ^ 2 :=
    two_mul_eps_sqrt_dt_mul_l2Norm_sq_le (le_of_lt hε) (le_of_lt hdt) v
  have hdt_l2 : (8 * ε₀⁻¹) * dt * (l2Norm v.1) ^ 2 ≤
      (4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt) * (hMinusOneInner v v + ε ^ 2 * dt * (gradNorm v.1) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ 4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt)
    have hrt_sq : Real.sqrt dt * Real.sqrt dt = dt := Real.mul_self_sqrt (le_of_lt hdt)
    have hε_cancel : ε⁻¹ * ε = 1 := inv_mul_cancel₀ (ne_of_gt hε)
    have heq : (4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt) * (2 * ε * Real.sqrt dt * (l2Norm v.1) ^ 2) =
        (8 * ε₀⁻¹) * dt * (l2Norm v.1) ^ 2 := by
      calc _ = 8 * ε₀⁻¹ * (ε⁻¹ * ε) * (Real.sqrt dt * Real.sqrt dt) * (l2Norm v.1) ^ 2 := by ring
        _ = (8 * ε₀⁻¹) * dt * (l2Norm v.1) ^ 2 := by rw [hε_cancel, hrt_sq]; ring
    linarith
  have hnorm_ge : hMinusOneInner v v + ε ^ 2 * dt * (gradNorm v.1) ^ 2 ≤
      (precondNorm ε dt v) ^ 2 := by
    rw [sq_precondNorm ε (le_of_lt hdt), precondInner_def, ← sq_gradNorm]
    have hcell_nn : 0 ≤ dt * cellInner v.1 v.1 :=
      mul_nonneg (le_of_lt hdt) (cellInner_self_nonneg v.1)
    linarith
  have hconst_nn : 0 ≤ 4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt := by positivity
  have hmid : (4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt) *
      (hMinusOneInner v v + ε ^ 2 * dt * (gradNorm v.1) ^ 2) ≤
      (4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt) * (precondNorm ε dt v) ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_ge hconst_nn
  rw [psdSecondVar_def, h1, ← sq_gradNorm, psdSecondVarConst_def]
  have hdt2 : dt * cellInner (fun p ↦ floryHugginsSecondDeriv (θ p) * v.1 p) v.1 ≤
      (8 * ε₀⁻¹) * dt * (l2Norm v.1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hdt)
    linarith
  nlinarith

lemma sep_on_segment {N : ℕ} {ε₀ : ℝ} {u v θ : GridFun N}
    (hu : ∀ p, ε₀ / 4 ≤ 1 + u p ∧ ε₀ / 4 ≤ 1 - u p)
    (hv : ∀ p, ε₀ / 4 ≤ 1 + v p ∧ ε₀ / 4 ≤ 1 - v p)
    (hseg : ∀ p, ∃ s ∈ Set.Icc (0 : ℝ) 1, θ p = (1 - s) * u p + s * v p) :
    ∀ p, ε₀ / 4 ≤ 1 + θ p ∧ ε₀ / 4 ≤ 1 - θ p := by
  intro p
  obtain ⟨s, hs, hθ⟩ := hseg p
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  rw [hθ]
  constructor
  · have heq : 1 + ((1 - s) * u p + s * v p) = (1 - s) * (1 + u p) + s * (1 + v p) := by ring
    rw [heq]
    nlinarith [(hu p).1, (hv p).1]
  · have heq : 1 - ((1 - s) * u p + s * v p) = (1 - s) * (1 - u p) + s * (1 - v p) := by ring
    rw [heq]
    nlinarith [(hu p).2, (hv p).2]

private lemma zmod_two_eq (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma sum_zmod_two (f : ZMod 2 → ℝ) : ∑ i : ZMod 2, f i = f 0 + f 1 := by
  have h1 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h1, Finset.sum_pair zmod_two_one_ne_zero.symm]

private lemma meshSize_two : meshSize 2 = (1 / 2 : ℝ) := by
  have h1 : gridMean (fun _ : GridIdx 2 ↦ (1 : ℝ)) = 1 := gridMean_const 1
  rw [gridMean_def, cellInner_def] at h1
  have hsum : ∑ _p : GridIdx 2, (1 : ℝ) * 1 = 4 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_zmod_two]
    norm_num
  rw [hsum] at h1
  have hpos : 0 < meshSize 2 := meshSize_pos 2
  nlinarith

/-- Explicit counterexample disproving the literal statement of Lemma 4.4
even under $2 \le \theta_0 \le 4$ and $0 < \Delta t < 1$: pointwise separation at iterate
$\phi^{(n)}$ alone does not prevent $\phi^{(n+1)}$ from approaching $\pm 1$ closely enough that
$|\delta_{\phi\phi} J_h(\phi^{(n+1)})(d_n, d_n)| > C_{\mathrm{D2}} \|d_n\|_{A_h}^2$. -/
theorem lemma4_literal_counterexample :
    ¬ (∀ (N : ℕ) [NeZero N] (θ₀ ε dt ε₀ : ℝ),
      2 ≤ θ₀ → θ₀ ≤ 4 → 0 < ε → 0 < dt → dt < 1 → 0 < ε₀ → ε₀ ≤ 1 →
      ∀ (uPrev : GridFun N), (∀ p, |uPrev p| < 1) → |gridMean uPrev| < 1 → ∀ n : ℕ,
        (∀ p, ε₀ / 4 ≤ 1 + psdIter θ₀ ε dt uPrev n p ∧
              ε₀ / 4 ≤ 1 - psdIter θ₀ ε dt uPrev n p) →
        ∀ θ : GridFun N,
          (∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ p,
            θ p = (1 - s) * psdIter θ₀ ε dt uPrev n p +
              s * psdIter θ₀ ε dt uPrev (n + 1) p) →
          |psdSecondVar ε dt θ
              (psdSearchDir θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n)).1
              (psdSearchDir θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n)).1| ≤
            (1 + 4 * ε₀⁻¹ * ε⁻¹ * Real.sqrt dt) *
              (precondNorm ε dt
                (psdSearchDir θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n))) ^ 2) := by
  intro hall
  let dt : ℝ := 1 / 1024
  have hdt_pos : 0 < dt := by dsimp [dt]; norm_num
  have hdt_lt1 : dt < 1 := by dsimp [dt]; norm_num
  let uPrev : GridFun 2 := fun p ↦ if p = (0, 0) then -(31 / 32 : ℝ) else 31 / 32
  have huPrev00 : uPrev (0, 0) = -(31 / 32) := by simp [uPrev]
  have huPrev01 : uPrev (0, 1) = 31 / 32 := by simp [uPrev]
  have huPrev10 : uPrev (1, 0) = 31 / 32 := by simp [uPrev]
  have huPrev11 : uPrev (1, 1) = 31 / 32 := by simp [uPrev]
  have h2cases : ∀ (P : GridIdx 2 → Prop),
      P (0, 0) → P (0, 1) → P (1, 0) → P (1, 1) → ∀ p : GridIdx 2, P p := by
    intro P h00 h01 h10 h11 ⟨i, j⟩
    rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have huPrev_bnd : ∀ p : GridIdx 2, |uPrev p| < 1 :=
    h2cases _ (by rw [huPrev00]; norm_num) (by rw [huPrev01]; norm_num)
      (by rw [huPrev10]; norm_num) (by rw [huPrev11]; norm_num)
  have huPrev_sep : ∀ p : GridIdx 2,
      (1 / 8 : ℝ) / 4 ≤ 1 + psdIter 3 1 dt uPrev 0 p ∧
      (1 / 8 : ℝ) / 4 ≤ 1 - psdIter 3 1 dt uPrev 0 p := by
    intro p
    rw [psdIter_zero]
    revert p
    exact h2cases _ (by rw [huPrev00]; constructor <;> norm_num)
      (by rw [huPrev01]; constructor <;> norm_num)
      (by rw [huPrev10]; constructor <;> norm_num)
      (by rw [huPrev11]; constructor <;> norm_num)
  have hsum_grid : ∀ f : GridIdx 2 → ℝ,
      ∑ p : GridIdx 2, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
    intro f
    rw [Fintype.sum_prod_type]
    simp only [sum_zmod_two]
    ring
  have hmean_uPrev : gridMean uPrev = 31 / 64 := by
    rw [gridMean_def, cellInner_def, meshSize_two, hsum_grid]
    simp only [mul_one, huPrev00, huPrev01, huPrev10, huPrev11]
    norm_num
  have hmean_bnd : |gridMean uPrev| < 1 := by
    rw [hmean_uPrev]
    norm_num
  let u1 : GridFun 2 := psdIter 3 1 dt uPrev 1
  have hu1_seg : ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : GridIdx 2,
      u1 p = (1 - s) * psdIter 3 1 dt uPrev 0 p + s * psdIter 3 1 dt uPrev 1 p :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ ↦ by ring⟩
  have hineq := hall 2 3 1 dt (1 / 8) (by norm_num) (by norm_num) zero_lt_one hdt_pos hdt_lt1
    (by norm_num) (by norm_num) uPrev huPrev_bnd hmean_bnd 0 huPrev_sep u1 hu1_seg
  rw [psdIter_zero] at hineq
  let eA : GridFun 2 := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  let eB : GridFun 2 := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then 1 else -1
  have heA00 : eA (0, 0) = 1 := by simp [eA]
  have heA01 : eA (0, 1) = 0 := by simp [eA]
  have heA10 : eA (1, 0) = 0 := by simp [eA]
  have heA11 : eA (1, 1) = -1 := by simp [eA]
  have heB00 : eB (0, 0) = 1 := by simp [eB]
  have heB01 : eB (0, 1) = -1 := by simp [eB]
  have heB10 : eB (1, 0) = -1 := by simp [eB]
  have heB11 : eB (1, 1) = 1 := by simp [eB]
  have hmean_eA : gridMean eA = 0 := by
    rw [gridMean_def, cellInner_def, meshSize_two, hsum_grid]
    simp only [mul_one, heA00, heA01, heA10, heA11]
    norm_num
  have hmean_eB : gridMean eB = 0 := by
    rw [gridMean_def, cellInner_def, meshSize_two, hsum_grid]
    simp only [mul_one, heB00, heB01, heB10, heB11]
    norm_num
  let wA : MeanZeroGrid 2 := ⟨eA, (mem_meanZeroGrid_iff _).mpr hmean_eA⟩
  let wB : MeanZeroGrid 2 := ⟨eB, (mem_meanZeroGrid_iff _).mpr hmean_eB⟩
  have h01 : (0 : ZMod 2) + 1 = 1 := rfl
  have h0m1 : (0 : ZMod 2) - 1 = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1m1 : (1 : ZMod 2) - 1 = 0 := by decide
  have hlap_eA : discreteLaplacian eA = (-16 : ℝ) • eA := by
    ext ⟨i, j⟩
    rw [Pi.smul_apply, smul_eq_mul, discreteLaplacian_apply, meshSize_two]
    rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl
    · rw [h01, h0m1, heA00, heA10, heA01]; ring
    · rw [h01, h0m1, h11, h1m1, heA01, heA11, heA00]; ring
    · rw [h01, h0m1, h11, h1m1, heA10, heA00, heA11]; ring
    · rw [h11, h1m1, heA11, heA01, heA10]; ring
  have hlap_eB : discreteLaplacian eB = (-32 : ℝ) • eB := by
    ext ⟨i, j⟩
    rw [Pi.smul_apply, smul_eq_mul, discreteLaplacian_apply, meshSize_two]
    rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl
    · rw [h01, h0m1, heB00, heB10, heB01]; ring
    · rw [h01, h0m1, h11, h1m1, heB01, heB11, heB00]; ring
    · rw [h01, h0m1, h11, h1m1, heB10, heB00, heB11]; ring
    · rw [h11, h1m1, heB11, heB01, heB10]; ring
  have hinv_solve : ∀ (w : MeanZeroGrid 2) (k : ℝ) (hk : k ≠ 0),
      discreteLaplacian w.1 = (-k) • w.1 →
      (weightedInvElliptic (unitEdgeCoeff 2) w).1 = k⁻¹ • w.1 := by
    intro w k hk hlap_w
    have hlap_diff : discreteLaplacian
        ((weightedInvElliptic (unitEdgeCoeff 2) w).1 - k⁻¹ • w.1) = 0 := by
      rw [discreteLaplacian_sub, discreteLaplacian_weightedInvElliptic, discreteLaplacian_smul,
        hlap_w]
      ext p
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp [hk]
      ring
    have hconst := const_of_discreteLaplacian_zero hlap_diff
    have hmean_diff : gridMean ((weightedInvElliptic (unitEdgeCoeff 2) w).1 - k⁻¹ • w.1) = 0 := by
      rw [gridMean_sub, gridMean_smul,
        (mem_meanZeroGrid_iff _).mp (weightedInvElliptic (unitEdgeCoeff 2) w).2,
        (mem_meanZeroGrid_iff _).mp w.2, mul_zero, sub_zero]
    have hconst_val : ∀ p : GridIdx 2,
        ((weightedInvElliptic (unitEdgeCoeff 2) w).1 - k⁻¹ • w.1) p =
          ((weightedInvElliptic (unitEdgeCoeff 2) w).1 - k⁻¹ • w.1) (0, 0) :=
      fun p ↦ hconst p (0, 0)
    have hgrid_const : ((weightedInvElliptic (unitEdgeCoeff 2) w).1 - k⁻¹ • w.1) =
        fun _ ↦ ((weightedInvElliptic (unitEdgeCoeff 2) w).1 - k⁻¹ • w.1) (0, 0) :=
      funext hconst_val
    rw [hgrid_const, gridMean_const] at hmean_diff
    ext p
    have hp := hconst_val p
    rw [hmean_diff] at hp
    simp only [Pi.sub_apply] at hp
    linarith
  have hinv_wA : (weightedInvElliptic (unitEdgeCoeff 2) wA).1 = (1 / 16 : ℝ) • eA := by
    simpa [one_div] using hinv_solve wA 16 (by norm_num) hlap_eA
  have hinv_wB : (weightedInvElliptic (unitEdgeCoeff 2) wB).1 = (1 / 32 : ℝ) • eB := by
    simpa [one_div] using hinv_solve wB 32 (by norm_num) hlap_eB
  have hcell_AA : cellInner eA eA = 1 / 2 := by
    rw [cellInner_def, meshSize_two, hsum_grid, heA00, heA01, heA10, heA11]; norm_num
  have hcell_BB : cellInner eB eB = 1 := by
    rw [cellInner_def, meshSize_two, hsum_grid, heB00, heB01, heB10, heB11]; norm_num
  have hcell_AB : cellInner eA eB = 0 := by
    rw [cellInner_def, meshSize_two, hsum_grid, heA00, heA01, heA10, heA11,
      heB00, heB01, heB10, heB11]
    norm_num
  have hcell_BA : cellInner eB eA = 0 := by rw [cellInner_comm, hcell_AB]
  have hh1_AA : hMinusOneInner wA wA = 1 / 32 := by
    rw [hMinusOneInner_eq_cellInner, hinv_wA]
    change cellInner eA ((1 / 16 : ℝ) • eA) = 1 / 32
    rw [cellInner_smul_right, hcell_AA]; norm_num
  have hh1_BB : hMinusOneInner wB wB = 1 / 32 := by
    rw [hMinusOneInner_eq_cellInner, hinv_wB]
    change cellInner eB ((1 / 32 : ℝ) • eB) = 1 / 32
    rw [cellInner_smul_right, hcell_BB]; norm_num
  have hh1_AB : hMinusOneInner wA wB = 0 := by
    rw [hMinusOneInner_eq_cellInner, hinv_wB]
    change cellInner eA ((1 / 32 : ℝ) • eB) = 0
    rw [cellInner_smul_right, hcell_AB, mul_zero]
  have hgrad_AA : edgeInner (discreteGrad eA) (discreteGrad eA) = 8 := by
    have h := inner_discreteLaplacian_eq_neg eA eA
    rw [hlap_eA, cellInner_smul_right, hcell_AA] at h; linarith
  have hgrad_BB : edgeInner (discreteGrad eB) (discreteGrad eB) = 32 := by
    have h := inner_discreteLaplacian_eq_neg eB eB
    rw [hlap_eB, cellInner_smul_right, hcell_BB] at h; linarith
  have hgrad_AB : edgeInner (discreteGrad eA) (discreteGrad eB) = 0 := by
    have h := inner_discreteLaplacian_eq_neg eA eB
    rw [hlap_eB, cellInner_smul_right, hcell_AB] at h; linarith
  have huPrev_decomp : uPrev = (fun _ ↦ (31 / 64 : ℝ)) - (31 / 32 : ℝ) • eA -
      (31 / 64 : ℝ) • eB := by
    ext p; revert p
    refine h2cases _ ?_ ?_ ?_ ?_ <;>
      simp [huPrev00, huPrev01, huPrev10, huPrev11, heA00, heA01, heA10, heA11,
        heB00, heB01, heB10, heB11] <;> norm_num
  have hlap_uPrev : discreteLaplacian uPrev = (31 / 2 : ℝ) • eA + (31 / 2 : ℝ) • eB := by
    rw [huPrev_decomp, discreteLaplacian_sub, discreteLaplacian_sub, discreteLaplacian_smul,
      discreteLaplacian_smul, hlap_eA, hlap_eB]
    have hlap_const : discreteLaplacian (fun _ : GridIdx 2 ↦ (31 / 64 : ℝ)) = 0 := by
      ext ⟨i, j⟩
      rw [discreteLaplacian_apply, Pi.zero_apply]; ring
    rw [hlap_const]
    ext p
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  let L : ℝ := Real.log 63
  let c : ℝ := 93 / 32 - L
  let cA : ℝ := (31 / 2 - c) / 81
  let cB : ℝ := (31 - c) / 130
  have hexp1_ge : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg zero_le_one 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    exact hs
  have hlog63_lt : L < 17 / 4 := by
    have hpow : (63 : ℝ) ^ 4 < (Real.exp (17 / 4)) ^ 4 := by
      have h1 : (63 : ℝ) ^ 4 < (8 / 3 : ℝ) ^ 17 := by norm_num
      have h2 : (8 / 3 : ℝ) ^ 17 ≤ (Real.exp 1) ^ 17 :=
        pow_le_pow_left₀ (by norm_num) hexp1_ge 17
      have h3 : (Real.exp 1) ^ 17 = Real.exp 17 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (Real.exp (17 / 4)) ^ 4 = Real.exp 17 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith only [h1, h2, h3, h4]
    have hexp_lt := lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hpow
    have hlog := Real.log_lt_log (by norm_num) hexp_lt
    rwa [Real.log_exp] at hlog
  have hlog63_gt : 4 < L := by
    have hexp_neg := Real.add_one_lt_exp (show -(1 / 16 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg] at hexp_neg
    have h16 : Real.exp (1 / 16) < 16 / 15 := by
      calc Real.exp (1 / 16) = ((Real.exp (1 / 16))⁻¹)⁻¹ := (inv_inv _).symm
        _ < (15 / 16 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) (by linarith only [hexp_neg])
        _ = 16 / 15 := by norm_num
    have hpow64 : Real.exp 4 < 63 := by
      have h1 := pow_lt_pow_left₀ h16 (Real.exp_pos _).le (n := 64) (by norm_num)
      have h2 : (Real.exp (1 / 16)) ^ 64 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (16 / 15 : ℝ) ^ 64 < 63 := by norm_num
      linarith only [h1, h2, h3]
    have hlog := Real.log_lt_log (Real.exp_pos _) hpow64
    rwa [Real.log_exp] at hlog
  have hcA_eq : cA = (403 + 32 * L) / 2592 := by dsimp [cA, c]; ring
  have hcB_eq : cB = (899 + 32 * L) / 4160 := by dsimp [cB, c]; ring
  have hcA_lo : (2048 / 10000 : ℝ) ≤ cA := by rw [hcA_eq]; linarith only [hlog63_gt]
  have hcA_hi : cA ≤ (208 / 1000 : ℝ) := by rw [hcA_eq]; linarith only [hlog63_lt]
  have hcB_lo : (2468 / 10000 : ℝ) ≤ cB := by rw [hcB_eq]; linarith only [hlog63_gt]
  have hcB_hi : cB ≤ (249 / 1000 : ℝ) := by rw [hcB_eq]; linarith only [hlog63_lt]
  have hd11_eq : cB - cA = (20429 - 1568 * L) / 336960 := by rw [hcA_eq, hcB_eq]; ring
  have hd11_lo : (408 / 10000 : ℝ) ≤ cB - cA := by rw [hd11_eq]; linarith only [hlog63_lt]
  have hd11_hi : cB - cA ≤ (421 / 10000 : ℝ) := by rw [hd11_eq]; linarith only [hlog63_gt]
  have hpre_wA : precondOp 1 dt wA = (81 / 1024 : ℝ) • wA := by
    ext p
    rw [precondOp_apply, hinv_wA, hlap_eA, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    dsimp [wA, dt]; ring
  have hpre_wB : precondOp 1 dt wB = (65 / 1024 : ℝ) • wB := by
    ext p
    rw [precondOp_apply, hinv_wB, hlap_eB, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    dsimp [wB, dt]; ring
  have hd0_eq : psdSearchDir 3 1 dt uPrev uPrev = cA • wA + cB • wB := by
    have hfh00 : floryHugginsDeriv (-(31 / 32 : ℝ)) = -L := by
      rw [floryHugginsDeriv_def, ← Real.log_div (by norm_num) (by norm_num)]
      have h1 : ((1 : ℝ) + -(31 / 32)) / (1 - -(31 / 32)) = (63 : ℝ)⁻¹ := by norm_num
      rw [h1, Real.log_inv]
    have hfh_pos : ∀ s : ℝ, s = 31 / 32 → floryHugginsDeriv s = L := by
      intro s hs
      rw [hs, floryHugginsDeriv_def, ← Real.log_div (by norm_num) (by norm_num)]
      have h1 : ((1 : ℝ) + 31 / 32) / (1 - 31 / 32) = 63 := by norm_num
      rw [h1]
    have hzero : (weightedInvElliptic (unitEdgeCoeff 2) (toMeanZero (uPrev - uPrev))).1 = 0 := by
      have hz : toMeanZero (uPrev - uPrev) = 0 := by ext q; simp [toMeanZero_apply]
      rw [hz, map_zero, ZeroMemClass.coe_zero]
    have hrhs_fn : (fun p ↦ 3 * dt * uPrev p - nonlinearOp 1 dt uPrev uPrev p) =
        (fun _ ↦ dt * (c / 2)) + (dt * (31 / 2 - c)) • eA + (dt * (31 / 2 - c / 2)) • eB := by
      ext ⟨i, j⟩
      rw [nonlinearOp_apply, hzero, Pi.zero_apply, zero_add]
      have hlap_p := congr_fun hlap_uPrev (i, j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlap_p ⊢
      rw [hlap_p]
      rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl
      · rw [huPrev00, hfh00, heA00, heB00]; dsimp [c]; ring
      · rw [huPrev01, hfh_pos _ rfl, heA01, heB01]; dsimp [c]; ring
      · rw [huPrev10, hfh_pos _ rfl, heA10, heB10]; dsimp [c]; ring
      · rw [huPrev11, hfh_pos _ rfl, heA11, heB11]; dsimp [c]; ring
    have hmean_rhs : gridMean (fun p ↦ 3 * dt * uPrev p - nonlinearOp 1 dt uPrev uPrev p) =
        dt * (c / 2) := by
      rw [hrhs_fn, gridMean_add, gridMean_add, gridMean_const, gridMean_smul, hmean_eA,
        gridMean_smul, hmean_eB]
      ring
    have hrhs_toMean : toMeanZero (fun p ↦ 3 * dt * uPrev p - nonlinearOp 1 dt uPrev uPrev p) =
        (dt * (31 / 2 - c)) • wA + (dt * (31 / 2 - c / 2)) • wB := by
      ext p
      have hp := congr_fun hrhs_fn p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
      simp only [toMeanZero_apply, hmean_rhs, hp, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [wA, wB]; ring
    have hpre_eq : precondOp 1 dt (cA • wA + cB • wB) =
        toMeanZero (fun p ↦ 3 * dt * uPrev p - nonlinearOp 1 dt uPrev uPrev p) := by
      rw [map_add, map_smul, map_smul, hpre_wA, hpre_wB, hrhs_toMean]
      congr 1
      · rw [smul_smul]; congr 1; dsimp [cA, dt]; ring
      · rw [smul_smul]; congr 1; dsimp [cB, dt]; ring
    exact precondOp_injective (N := 2) 1 hdt_pos
      (by rw [precondOp_psdSearchDir hdt_pos, hpre_eq])
  let d₀ := psdSearchDir 3 1 dt uPrev uPrev
  have hd0_val : d₀.1 = cA • eA + cB • eB := by
    dsimp [d₀]; rw [hd0_eq]; rfl
  have hd0_00 : d₀.1 (0, 0) = cA + cB := by
    rw [hd0_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, heA00,
      heB00]; ring
  have hd0_01 : d₀.1 (0, 1) = -cB := by
    rw [hd0_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, heA01,
      heB01]; ring
  have hd0_10 : d₀.1 (1, 0) = -cB := by
    rw [hd0_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, heA10,
      heB10]; ring
  have hd0_11 : d₀.1 (1, 1) = cB - cA := by
    rw [hd0_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, heA11,
      heB11]; ring
  have hd0_ne : d₀ ≠ 0 := by
    intro h0
    have hv := congr_fun (congr_arg Subtype.val h0) (1, 1)
    rw [hd0_11, ZeroMemClass.coe_zero, Pi.zero_apply] at hv
    linarith only [hv, hd11_lo]
  let α₀ := psdAlpha 3 1 dt uPrev uPrev
  have hα₀_pos : 0 < α₀ :=
    psdAlpha_pos zero_lt_one hdt_pos huPrev_bnd
      ((inAdmissibleSet_iff _ _).mpr (by rw [sub_self, gridMean_zero])) hd0_ne
  have hu1_eq : u1 = uPrev + α₀ • d₀.1 := by
    dsimp [u1]; rw [psdIter_succ, psdIter_zero, psdStep_def]
  have hu1_bnd : ∀ p : GridIdx 2, |u1 p| < 1 :=
    psdIter_linfNorm_lt_one (θ₀ := 3) zero_lt_one hdt_pos huPrev_bnd 1
  have hu1_11_lt : u1 (1, 1) < 1 := (abs_lt.mp (hu1_bnd (1, 1))).2
  have hu1_11_eq : u1 (1, 1) = 31 / 32 + α₀ * (cB - cA) := by
    rw [hu1_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huPrev11, hd0_11]
  have hα₀_lt : α₀ < (1 / 32 : ℝ) / (408 / 10000) := by
    have h1 : α₀ * (cB - cA) < 1 / 32 := by linarith only [hu1_11_lt, hu1_11_eq]
    have h2 : α₀ * (408 / 10000 : ℝ) < 1 / 32 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd11_lo hα₀_pos.le) h1
    exact (lt_div_iff₀ (by norm_num)).mpr h2
  have hu1_00_eq : u1 (0, 0) = -(31 / 32) + α₀ * (cA + cB) := by
    rw [hu1_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huPrev00, hd0_00]
  have hu1_01_eq : u1 (0, 1) = 31 / 32 - α₀ * cB := by
    rw [hu1_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huPrev01, hd0_01]; ring
  have hu1_10_eq : u1 (1, 0) = 31 / 32 - α₀ * cB := by
    rw [hu1_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huPrev10, hd0_10]; ring
  have hu1_00_neg : u1 (0, 0) < 0 := by
    have hmul : α₀ * (cA + cB) < ((1 / 32 : ℝ) / (408 / 10000)) * (208 / 1000 + 249 / 1000) :=
      mul_lt_mul hα₀_lt (by linarith only [hcA_hi, hcB_hi])
        (by linarith only [hcA_lo, hcB_lo]) (by norm_num)
    linarith only [hu1_00_eq, hmul]
  have hu1_01_pos : 0 < u1 (0, 1) := by
    have hmul : α₀ * cB < ((1 / 32 : ℝ) / (408 / 10000)) * (249 / 1000) :=
      mul_lt_mul hα₀_lt hcB_hi (by linarith only [hcB_lo]) (by norm_num)
    linarith only [hu1_01_eq, hmul]
  have hcrit : psdFirstVar 3 1 dt uPrev u1 d₀.1 = 0 := by
    simpa only [psdIter_zero, zero_add] using
      psdIter_step_zero_deriv (θ₀ := 3) zero_lt_one hdt_pos huPrev_bnd 0
  have hto_u1 : toMeanZero (u1 - uPrev) = α₀ • d₀ := by
    ext p
    have hdmean : gridMean d₀.1 = 0 := (mem_meanZeroGrid_iff d₀.1).mp d₀.2
    have hsub : u1 - uPrev = α₀ • d₀.1 := by rw [hu1_eq]; ext q; simp
    rw [toMeanZero_apply, hsub, gridMean_smul, hdmean, mul_zero, sub_zero]
    rfl
  have ht1_eq : cellInner (weightedInvElliptic (unitEdgeCoeff 2) (toMeanZero (u1 - uPrev))).1
      d₀.1 = α₀ * ((cA ^ 2 + cB ^ 2) / 32) := by
    rw [hto_u1, cellInner_comm, ← hMinusOneInner_eq_cellInner, hMinusOneInner_smul_right,
      show d₀ = cA • wA + cB • wB from hd0_eq]
    simp only [hMinusOneInner_add_left, hMinusOneInner_add_right, hMinusOneInner_smul_left,
      hMinusOneInner_smul_right, hh1_AA, hh1_BB, hh1_AB, hMinusOneInner_comm wB wA]
    ring
  have ht3_eq : (1 : ℝ) ^ 2 * dt * edgeInner (discreteGrad u1) (discreteGrad d₀.1) =
      dt * (-(31 / 4) * cA - (31 / 2) * cB + α₀ * (8 * cA ^ 2 + 32 * cB ^ 2)) := by
    have h1 : edgeInner (discreteGrad uPrev) (discreteGrad d₀.1) =
        -(31 / 4) * cA - (31 / 2) * cB := by
      have h := inner_discreteLaplacian_eq_neg d₀.1 uPrev
      rw [cellInner_comm, edgeInner_grad_comm, hlap_uPrev, hd0_val] at h
      simp only [cellInner_add_left, cellInner_add_right, cellInner_smul_left,
        cellInner_smul_right, hcell_AA, hcell_BB, hcell_AB, hcell_BA] at h
      rw [hd0_val]; linarith only [h]
    have h2 : edgeInner (discreteGrad d₀.1) (discreteGrad d₀.1) =
        8 * cA ^ 2 + 32 * cB ^ 2 := by
      rw [hd0_val]
      simp only [edgeInner_grad_add_left, edgeInner_grad_add_right, edgeInner_grad_smul_left,
        edgeInner_grad_smul_right, hgrad_AA, hgrad_BB, edgeInner_grad_comm eB eA, hgrad_AB]
      ring
    rw [hu1_eq, edgeInner_grad_add_left, edgeInner_grad_smul_left, h1, h2]
    ring
  have ht4_eq : cellInner (fun p ↦ 3 * dt * uPrev p) d₀.1 =
      -(3 * dt * (31 / 64) * (cA + cB)) := by
    have hlin : (fun p : GridIdx 2 ↦ 3 * dt * uPrev p) = (3 * dt) • uPrev := by ext p; simp
    have hu_in : cellInner uPrev d₀.1 = -(31 / 64) * (cA + cB) := by
      rw [huPrev_decomp]
      have hconst0 : cellInner (fun _ : GridIdx 2 ↦ (31 / 64 : ℝ)) d₀.1 = 0 :=
        @cellInner_const_meanZero 2 _ (fun _ ↦ (31 / 64 : ℝ)) (fun _ _ ↦ rfl) d₀
      rw [cellInner_sub_left, cellInner_sub_left, hconst0, cellInner_smul_left,
        cellInner_smul_left, hd0_val, cellInner_add_right, cellInner_add_right,
        cellInner_smul_right, cellInner_smul_right, cellInner_smul_right, cellInner_smul_right,
        hcell_AA, hcell_BB, hcell_AB, hcell_BA]
      ring
    rw [hlin, cellInner_smul_left, hu_in]
    ring
  have ht2_eq : dt * cellInner (fun p ↦ floryHugginsDeriv (u1 p)) d₀.1 =
      (dt / 4) * ((cA + cB) * floryHugginsDeriv (u1 (0, 0)) -
        2 * cB * floryHugginsDeriv (u1 (0, 1)) +
        (cB - cA) * floryHugginsDeriv (u1 (1, 1))) := by
    rw [cellInner_def, meshSize_two, hsum_grid, hd0_00, hd0_01, hd0_10, hd0_11,
      show u1 (1, 0) = u1 (0, 1) by rw [hu1_10_eq, hu1_01_eq]]
    ring
  have hfh00_neg : (cA + cB) * floryHugginsDeriv (u1 (0, 0)) ≤ 0 := by
    have h1 := (abs_lt.mp (hu1_bnd (0, 0))).1
    have hratio : (1 + u1 (0, 0)) / (1 - u1 (0, 0)) ≤ 1 := by
      rw [div_le_one (by linarith only [hu1_00_neg])]
      linarith only [hu1_00_neg]
    have hfh_neg : floryHugginsDeriv (u1 (0, 0)) ≤ 0 := by
      rw [floryHugginsDeriv_def,
        ← Real.log_div (by linarith only [h1]) (by linarith only [hu1_00_neg])]
      exact Real.log_nonpos
        (div_pos (by linarith only [h1]) (by linarith only [hu1_00_neg])).le hratio
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hcA_lo, hcB_lo]) hfh_neg
  have hfh01_nonneg : 0 ≤ floryHugginsDeriv (u1 (0, 1)) := by
    have h2 := (abs_lt.mp (hu1_bnd (0, 1))).2
    have hratio : 1 ≤ (1 + u1 (0, 1)) / (1 - u1 (0, 1)) := by
      rw [one_le_div (by linarith only [h2])]
      linarith only [hu1_01_pos]
    rw [floryHugginsDeriv_def,
      ← Real.log_div (by linarith only [hu1_01_pos]) (by linarith only [h2])]
    exact Real.log_nonneg hratio
  have hfh01_neg : -(2 * cB * floryHugginsDeriv (u1 (0, 1))) ≤ 0 := by
    have hprod : 0 ≤ 2 * cB * floryHugginsDeriv (u1 (0, 1)) :=
      mul_nonneg (by linarith only [hcB_lo]) hfh01_nonneg
    linarith only [hprod]
  have hrem_bd : α₀ * ((cA ^ 2 + cB ^ 2) / 32) +
      dt * (-(31 / 4) * cA - (31 / 2) * cB + α₀ * (8 * cA ^ 2 + 32 * cB ^ 2)) +
      3 * dt * (31 / 64) * (cA + cB) ≤ -(35 / 100000 : ℝ) := by
    have hca2 : cA ^ 2 ≤ (208 / 1000 : ℝ) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hcA_hi hcA_hi (by linarith only [hcA_lo]) (by norm_num)
    have hcb2 : cB ^ 2 ≤ (249 / 1000 : ℝ) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hcB_hi hcB_hi (by linarith only [hcB_lo]) (by norm_num)
    have h1 : α₀ * ((cA ^ 2 + cB ^ 2) / 32) ≤
        ((1 / 32 : ℝ) / (408 / 10000)) * (((208 / 1000) ^ 2 + (249 / 1000) ^ 2) / 32) :=
      mul_le_mul hα₀_lt.le (by linarith only [hca2, hcb2]) (by positivity) (by norm_num)
    have h2 : α₀ * (8 * cA ^ 2 + 32 * cB ^ 2) ≤
        ((1 / 32 : ℝ) / (408 / 10000)) * (8 * (208 / 1000) ^ 2 + 32 * (249 / 1000) ^ 2) :=
      mul_le_mul hα₀_lt.le (by linarith only [hca2, hcb2]) (by positivity) (by norm_num)
    dsimp [dt]
    linarith only [h1, h2, hcA_lo, hcB_lo]
  have hfh11_lb : 30 < floryHugginsDeriv (u1 (1, 1)) := by
    rw [psdFirstVar_def, ht1_eq, ht2_eq, ht3_eq, ht4_eq] at hcrit
    have hterm : (35 / 100000 : ℝ) ≤ (dt / 4) * ((cB - cA) * floryHugginsDeriv (u1 (1, 1))) := by
      linarith only [hcrit, hfh00_neg, hfh01_neg, hrem_bd]
    have hcoef_le : (dt / 4) * (cB - cA) ≤ (1 / 1024 / 4 : ℝ) * (421 / 10000) := by
      dsimp [dt]
      exact mul_le_mul_of_nonneg_left hd11_hi (by norm_num)
    have hprod_gt : 30 * ((dt / 4) * (cB - cA)) < (35 / 100000 : ℝ) := by
      linarith only [hcoef_le]
    have hcoef_pos : 0 < (dt / 4) * (cB - cA) := by
      dsimp [dt]
      exact mul_pos (by norm_num) (by linarith only [hd11_lo])
    by_contra! hle
    have hmul : (dt / 4) * ((cB - cA) * floryHugginsDeriv (u1 (1, 1))) ≤
        30 * ((dt / 4) * (cB - cA)) := by
      calc (dt / 4) * ((cB - cA) * floryHugginsDeriv (u1 (1, 1)))
          = floryHugginsDeriv (u1 (1, 1)) * ((dt / 4) * (cB - cA)) := by ring
        _ ≤ 30 * ((dt / 4) * (cB - cA)) := mul_le_mul_of_nonneg_right hle hcoef_pos.le
    linarith only [hterm, hprod_gt, hmul]
  have hrem_lt : 1 - u1 (1, 1) < 2 * Real.exp (-30) := by
    have h1 := (abs_lt.mp (hu1_bnd (1, 1))).1
    have hpos : 0 < 1 - u1 (1, 1) := by linarith only [hu1_11_lt]
    have hdiv : 2 / (1 - u1 (1, 1)) > (1 + u1 (1, 1)) / (1 - u1 (1, 1)) := by
      exact div_lt_div_of_pos_right (by linarith only [hu1_11_lt]) hpos
    have hfh_eq : floryHugginsDeriv (u1 (1, 1)) =
        Real.log ((1 + u1 (1, 1)) / (1 - u1 (1, 1))) := by
      rw [floryHugginsDeriv_def, ← Real.log_div (by linarith only [h1]) hpos.ne']
    have hlog_gt : 30 < Real.log (2 / (1 - u1 (1, 1))) := by
      have h := Real.log_lt_log (div_pos (by linarith only [h1]) hpos) hdiv
      linarith only [h, hfh_eq, hfh11_lb]
    have hexp_gt : Real.exp 30 < 2 / (1 - u1 (1, 1)) := by
      have h := Real.exp_lt_exp.mpr hlog_gt
      rwa [Real.exp_log (div_pos zero_lt_two hpos)] at h
    have hmul : (1 - u1 (1, 1)) * Real.exp 30 < 2 := by
      rwa [lt_div_iff₀' hpos] at hexp_gt
    calc 1 - u1 (1, 1) = (1 - u1 (1, 1)) * Real.exp 30 * Real.exp (-30) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ < 2 * Real.exp (-30) := mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
  have hexp30_gt : (2 : ℝ) ^ 30 < Real.exp 30 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith only [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have hpow := pow_lt_pow_left₀ hexp1 (by norm_num) (n := 30) (by norm_num)
    have heq : (Real.exp 1) ^ 30 = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
    rwa [heq] at hpow
  have hsd11_gt : (2 : ℝ) ^ 29 < floryHugginsSecondDeriv (u1 (1, 1)) := by
    have h1 := (abs_lt.mp (hu1_bnd (1, 1))).1
    have hpos : 0 < 1 - u1 (1, 1) := by linarith only [hu1_11_lt]
    have hrem_inv : (2 : ℝ) ^ 29 < 1 / (1 - u1 (1, 1)) := by
      have hexp_inv : (2 * Real.exp (-30))⁻¹ = Real.exp 30 / 2 := by
        rw [mul_inv, Real.exp_neg, inv_inv]; ring
      have hinv := inv_strictAnti₀ hpos hrem_lt
      rw [hexp_inv, ← one_div] at hinv
      linarith only [hinv, hexp30_gt]
    rw [floryHugginsSecondDeriv_def]
    have hp : 0 < 1 / (1 + u1 (1, 1)) := div_pos zero_lt_one (by linarith only [h1])
    linarith only [hrem_inv, hp]
  have hsec_lb : 100 < psdSecondVar 1 dt u1 d₀.1 d₀.1 := by
    rw [psdSecondVar_def]
    have ht1 : 0 ≤ cellInner (weightedInvElliptic (unitEdgeCoeff 2) (toMeanZero d₀.1)).1 d₀.1 := by
      have hd_m : toMeanZero d₀.1 = d₀ :=
        Subtype.ext (toMeanZero_val_of_mean_zero ((mem_meanZeroGrid_iff d₀.1).mp d₀.2))
      rw [hd_m, cellInner_comm, ← hMinusOneInner_eq_cellInner]
      exact hMinusOneInner_self_nonneg d₀
    have ht3 : 0 ≤ (1 : ℝ) ^ 2 * dt * edgeInner (discreteGrad d₀.1) (discreteGrad d₀.1) := by
      rw [← sq_gradNorm]; positivity
    have ht2 : 100 < dt * cellInner (fun p ↦ floryHugginsSecondDeriv (u1 p) * d₀.1 p) d₀.1 := by
      have hsd_nn : ∀ p : GridIdx 2, 0 ≤ floryHugginsSecondDeriv (u1 p) * (d₀.1 p * d₀.1 p) :=
        fun p ↦ by
          have hp := abs_lt.mp (hu1_bnd p)
          exact mul_nonneg (floryHugginsSecondDeriv_pos hp.1 hp.2).le (mul_self_nonneg _)
      have hterm11 : floryHugginsSecondDeriv (u1 (1, 1)) * (d₀.1 (1, 1) * d₀.1 (1, 1)) ≤
          ∑ p : GridIdx 2, floryHugginsSecondDeriv (u1 p) * (d₀.1 p * d₀.1 p) := by
        rw [hsum_grid]
        have h00 := hsd_nn (0, 0)
        have h01 := hsd_nn (0, 1)
        have h10 := hsd_nn (1, 0)
        linarith only [h00, h01, h10]
      have hci_ge : dt * (meshSize 2) ^ 2 *
          (floryHugginsSecondDeriv (u1 (1, 1)) * (d₀.1 (1, 1) * d₀.1 (1, 1))) ≤
          dt * cellInner (fun p ↦ floryHugginsSecondDeriv (u1 p) * d₀.1 p) d₀.1 := by
        rw [cellInner_def]
        have hsum_eq : ∑ p : GridIdx 2, floryHugginsSecondDeriv (u1 p) * d₀.1 p * d₀.1 p =
            ∑ p : GridIdx 2, floryHugginsSecondDeriv (u1 p) * (d₀.1 p * d₀.1 p) := by
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hsum_eq, mul_assoc dt]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hterm11 (sq_nonneg _)) hdt_pos.le
      have hd11_sq : (408 / 10000 : ℝ) ^ 2 ≤ d₀.1 (1, 1) * d₀.1 (1, 1) := by
        rw [hd0_11, ← sq]
        exact pow_le_pow_left₀ (by norm_num) hd11_lo 2
      have hnum_lt : 100 < dt * (1 / 2 : ℝ) ^ 2 * ((2 : ℝ) ^ 29 * (408 / 10000 : ℝ) ^ 2) := by
        dsimp [dt]; norm_num
      have hmul_gt : (2 : ℝ) ^ 29 * (408 / 10000 : ℝ) ^ 2 <
          floryHugginsSecondDeriv (u1 (1, 1)) * (d₀.1 (1, 1) * d₀.1 (1, 1)) := by
        have h1 : (2 : ℝ) ^ 29 * (408 / 10000 : ℝ) ^ 2 ≤
            (2 : ℝ) ^ 29 * (d₀.1 (1, 1) * d₀.1 (1, 1)) :=
          mul_le_mul_of_nonneg_left hd11_sq (by positivity)
        have hd11_sq_pos : 0 < d₀.1 (1, 1) * d₀.1 (1, 1) := by
          rw [hd0_11]
          exact mul_pos (by linarith only [hd11_lo]) (by linarith only [hd11_lo])
        have h2 : (2 : ℝ) ^ 29 * (d₀.1 (1, 1) * d₀.1 (1, 1)) <
            floryHugginsSecondDeriv (u1 (1, 1)) * (d₀.1 (1, 1) * d₀.1 (1, 1)) :=
          mul_lt_mul_of_pos_right hsd11_gt hd11_sq_pos
        linarith only [h1, h2]
      rw [meshSize_two] at hci_ge
      have hci_gt : dt * (1 / 2 : ℝ) ^ 2 * ((2 : ℝ) ^ 29 * (408 / 10000 : ℝ) ^ 2) <
          dt * (1 / 2 : ℝ) ^ 2 *
            (floryHugginsSecondDeriv (u1 (1, 1)) * (d₀.1 (1, 1) * d₀.1 (1, 1))) :=
        mul_lt_mul_of_pos_left hmul_gt (mul_pos hdt_pos (by norm_num))
      exact lt_trans hnum_lt (lt_of_lt_of_le hci_gt hci_ge)
    linarith only [ht1, ht2, ht3]
  have hnorm_ub : (precondNorm 1 dt d₀) ^ 2 ≤ 1 := by
    rw [sq_precondNorm 1 hdt_pos.le, precondInner_def]
    have hh1_d : hMinusOneInner d₀ d₀ = (cA ^ 2 + cB ^ 2) / 32 := by
      rw [show d₀ = cA • wA + cB • wB from hd0_eq]
      simp only [hMinusOneInner_add_left, hMinusOneInner_add_right, hMinusOneInner_smul_left,
        hMinusOneInner_smul_right, hh1_AA, hh1_BB, hh1_AB, hMinusOneInner_comm wB wA]
      ring
    have hcell_d : cellInner d₀.1 d₀.1 = cA ^ 2 / 2 + cB ^ 2 := by
      rw [hd0_val]
      simp only [cellInner_add_left, cellInner_add_right, cellInner_smul_left,
        cellInner_smul_right, hcell_AA, hcell_BB, hcell_AB, hcell_BA]
      ring
    have hgrad_d : edgeInner (discreteGrad d₀.1) (discreteGrad d₀.1) =
        8 * cA ^ 2 + 32 * cB ^ 2 := by
      rw [hd0_val]
      simp only [edgeInner_grad_add_left, edgeInner_grad_add_right, edgeInner_grad_smul_left,
        edgeInner_grad_smul_right, hgrad_AA, hgrad_BB, edgeInner_grad_comm eB eA, hgrad_AB]
      ring
    rw [hh1_d, hcell_d, hgrad_d]
    have hca2 : cA ^ 2 ≤ (208 / 1000 : ℝ) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hcA_hi hcA_hi (by linarith only [hcA_lo]) (by norm_num)
    have hcb2 : cB ^ 2 ≤ (249 / 1000 : ℝ) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hcB_hi hcB_hi (by linarith only [hcB_lo]) (by norm_num)
    dsimp [dt]
    linarith only [hca2, hcb2]
  have hsec_pos : 0 < psdSecondVar 1 dt u1 d₀.1 d₀.1 := by linarith only [hsec_lb]
  change |psdSecondVar 1 dt u1 d₀.1 d₀.1| ≤ _ at hineq
  rw [abs_of_pos hsec_pos] at hineq
  have hconst_eq : 1 + 4 * ((1 / 8 : ℝ))⁻¹ * (1 : ℝ)⁻¹ * Real.sqrt dt = 2 := by
    have hrt : Real.sqrt dt = 1 / 32 := by
      dsimp [dt]
      rw [show (1 / 1024 : ℝ) = (1 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt]; norm_num
  rw [hconst_eq] at hineq
  linarith only [hineq, hsec_lb, hnorm_ub]

private lemma hasDerivAt_floryHugginsPotential {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt floryHugginsPotential (floryHugginsDeriv s) s := by
  have heq : floryHugginsPotential =
      fun x ↦ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) :=
    funext floryHugginsPotential_def
  rw [heq, floryHugginsDeriv_def]
  have hp : 1 + s ≠ 0 := by linarith
  have hm : 1 - s ≠ 0 := by linarith
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id s).const_add 1
  have h2x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
  have h1log : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
    convert (Real.hasDerivAt_log hp).comp s h1x using 1
    · rfl
    · ring
  have h2log : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - s)) s := by
    convert (Real.hasDerivAt_log hm).comp s h2x using 1
    · rfl
    · ring
  have hsum := (h1x.mul h1log).add (h2x.mul h2log)
  convert hsum using 1
  field_simp [hp, hm]
  ring

private lemma hasDerivAt_floryHugginsDeriv {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt floryHugginsDeriv (floryHugginsSecondDeriv s) s := by
  have heq : floryHugginsDeriv = fun x ↦ Real.log (1 + x) - Real.log (1 - x) :=
    funext floryHugginsDeriv_def
  rw [heq, floryHugginsSecondDeriv_def]
  have hp : 1 + s ≠ 0 := by linarith
  have hm : 1 - s ≠ 0 := by linarith
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id s).const_add 1
  have h2x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
  have h1log : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
    convert (Real.hasDerivAt_log hp).comp s h1x using 1
    · rfl
    · ring
  have h2log : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - s)) s := by
    convert (Real.hasDerivAt_log hm).comp s h2x using 1
    · rfl
    · ring
  convert h1log.sub h2log using 1
  ring

private lemma hasDerivAt_psdEnergy_line {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ)
    (uPrev u : GridFun N) (hadm : inAdmissibleSet uPrev u) (d : MeanZeroGrid N) {t : ℝ}
    (ht : ∀ p, |u p + t * d.1 p| < 1) :
    HasDerivAt (fun s ↦ psdEnergy θ₀ ε dt uPrev (u + s • d.1))
      (psdFirstVar θ₀ ε dt uPrev (u + t • d.1) d.1) t := by
  let w : MeanZeroGrid N :=
    ⟨u - uPrev, (mem_meanZeroGrid_iff _).mpr ((inAdmissibleSet_iff _ _).mp hadm)⟩
  have hw_s : ∀ s : ℝ, hMinusOneSq ((u + s • d.1) - uPrev) =
      hMinusOneInner w w + 2 * s * hMinusOneInner w d + s ^ 2 * hMinusOneInner d d := by
    intro s
    have hmean_s : toMeanZero ((u + s • d.1) - uPrev) = w + s • d := by
      ext p
      have hmean0 : gridMean (u - uPrev) = 0 := (inAdmissibleSet_iff _ _).mp hadm
      have hdmean : gridMean d.1 = 0 := (mem_meanZeroGrid_iff d.1).mp d.2
      have hsub : (u + s • d.1) - uPrev = (u - uPrev) + s • d.1 := by ext q; simp; ring
      simp only [toMeanZero_apply, hsub, gridMean_add, gridMean_smul, hmean0, hdmean, mul_zero,
        add_zero, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, w]
      ring
    rw [hMinusOneSq_def, hmean_s]
    simp only [hMinusOneInner_add_left, hMinusOneInner_add_right, hMinusOneInner_smul_left,
      hMinusOneInner_smul_right, hMinusOneInner_comm d w]
    ring
  have hgrad_s : ∀ s : ℝ, (gradNorm (u + s • d.1)) ^ 2 =
      (gradNorm u) ^ 2 + 2 * s * edgeInner (discreteGrad u) (discreteGrad d.1) +
        s ^ 2 * (gradNorm d.1) ^ 2 := by
    intro s
    rw [sq_gradNorm, sq_gradNorm, sq_gradNorm, edgeInner_grad_add_left, edgeInner_grad_add_right,
      edgeInner_grad_add_right, edgeInner_grad_smul_left, edgeInner_grad_smul_right,
      edgeInner_grad_smul_left, edgeInner_grad_smul_right, edgeInner_grad_comm d.1 u]
    ring
  have hlin_s : ∀ s : ℝ, cellInner (fun p ↦ θ₀ * dt * uPrev p) (u + s • d.1) =
      cellInner (fun p ↦ θ₀ * dt * uPrev p) u +
        s * cellInner (fun p ↦ θ₀ * dt * uPrev p) d.1 := by
    intro s
    rw [cellInner_add_right, cellInner_smul_right]
  have heq_E : (fun s ↦ psdEnergy θ₀ ε dt uPrev (u + s • d.1)) = fun s ↦
      (1 / 2 : ℝ) * (hMinusOneInner w w + 2 * s * hMinusOneInner w d +
          s ^ 2 * hMinusOneInner d d) +
        dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N, floryHugginsPotential (u p + s * d.1 p)) +
        (ε ^ 2 * dt / 2) * ((gradNorm u) ^ 2 +
          2 * s * edgeInner (discreteGrad u) (discreteGrad d.1) +
          s ^ 2 * (gradNorm d.1) ^ 2) -
        (cellInner (fun p ↦ θ₀ * dt * uPrev p) u +
          s * cellInner (fun p ↦ θ₀ * dt * uPrev p) d.1) := by
    ext s
    rw [psdEnergy_def, hw_s s, hgrad_s s, hlin_s s, cellInner_def]
    have hsum : ∑ p : GridIdx N, floryHugginsPotential ((u + s • d.1) p) * 1 =
        ∑ p : GridIdx N, floryHugginsPotential (u p + s * d.1 p) := by
      refine Finset.sum_congr rfl fun p _ ↦ by simp
    rw [hsum]
  have hd1 : HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * (hMinusOneInner w w + 2 * s * hMinusOneInner w d +
        s ^ 2 * hMinusOneInner d d))
      (hMinusOneInner w d + t * hMinusOneInner d d) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * hMinusOneInner w d) (2 * hMinusOneInner w d) t := by
      convert ((hasDerivAt_id' t).const_mul 2).mul_const (hMinusOneInner w d) using 1
      ring
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 * hMinusOneInner d d)
        (2 * t * hMinusOneInner d d) t := by
      convert (hasDerivAt_pow 2 t).mul_const (hMinusOneInner d d) using 1
      ring
    convert (hlin.const_add (hMinusOneInner w w) |>.add hsq).const_mul (1 / 2 : ℝ) using 1
    ring
  have hd2 : HasDerivAt
      (fun s : ℝ ↦ dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N,
        floryHugginsPotential (u p + s * d.1 p)))
      (dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N,
        floryHugginsDeriv (u p + t * d.1 p) * d.1 p)) t := by
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ p : GridIdx N, floryHugginsPotential (u p + s * d.1 p))
        (∑ p : GridIdx N, floryHugginsDeriv (u p + t * d.1 p) * d.1 p) t := by
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      have harg : HasDerivAt (fun s : ℝ ↦ u p + s * d.1 p) (d.1 p) t := by
        convert ((hasDerivAt_id' t).mul_const (d.1 p)).const_add (u p) using 1
        ring
      have hp := abs_lt.mp (ht p)
      exact (hasDerivAt_floryHugginsPotential hp.1 hp.2).comp t harg
    exact (hsum.const_mul _).const_mul _
  have hd3 : HasDerivAt
      (fun s : ℝ ↦ (ε ^ 2 * dt / 2) * ((gradNorm u) ^ 2 +
        2 * s * edgeInner (discreteGrad u) (discreteGrad d.1) + s ^ 2 * (gradNorm d.1) ^ 2))
      (ε ^ 2 * dt * (edgeInner (discreteGrad u) (discreteGrad d.1) +
        t * (gradNorm d.1) ^ 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * edgeInner (discreteGrad u) (discreteGrad d.1))
        (2 * edgeInner (discreteGrad u) (discreteGrad d.1)) t := by
      convert ((hasDerivAt_id' t).const_mul 2).mul_const
        (edgeInner (discreteGrad u) (discreteGrad d.1)) using 1
      ring
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (gradNorm d.1) ^ 2)
        (2 * t * (gradNorm d.1) ^ 2) t := by
      convert (hasDerivAt_pow 2 t).mul_const ((gradNorm d.1) ^ 2) using 1
      ring
    convert (hlin.const_add ((gradNorm u) ^ 2) |>.add hsq).const_mul (ε ^ 2 * dt / 2) using 1
    ring
  have hd4 : HasDerivAt
      (fun s : ℝ ↦ cellInner (fun p ↦ θ₀ * dt * uPrev p) u +
        s * cellInner (fun p ↦ θ₀ * dt * uPrev p) d.1)
      (cellInner (fun p ↦ θ₀ * dt * uPrev p) d.1) t := by
    convert ((hasDerivAt_id' t).mul_const
      (cellInner (fun p ↦ θ₀ * dt * uPrev p) d.1)).const_add
      (cellInner (fun p ↦ θ₀ * dt * uPrev p) u) using 1
    ring
  rw [heq_E]
  have htot := ((hd1.add hd2).add hd3).sub hd4
  convert htot using 1
  have hinv_t : cellInner (weightedInvElliptic (unitEdgeCoeff N)
      (toMeanZero ((u + t • d.1) - uPrev))).1 d.1 =
      hMinusOneInner w d + t * hMinusOneInner d d := by
    have hmean_t : toMeanZero ((u + t • d.1) - uPrev) = w + t • d := by
      ext p
      have hmean0 : gridMean (u - uPrev) = 0 := (inAdmissibleSet_iff _ _).mp hadm
      have hdmean : gridMean d.1 = 0 := (mem_meanZeroGrid_iff d.1).mp d.2
      have hsub : (u + t • d.1) - uPrev = (u - uPrev) + t • d.1 := by ext q; simp; ring
      simp only [toMeanZero_apply, hsub, gridMean_add, gridMean_smul, hmean0, hdmean, mul_zero,
        add_zero, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, w]
      ring
    rw [hmean_t, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      cellInner_add_left, cellInner_smul_left, cellInner_comm _ d.1, cellInner_comm _ d.1,
      ← hMinusOneInner_eq_cellInner, ← hMinusOneInner_eq_cellInner, hMinusOneInner_comm d w]
  have hgrad_t : edgeInner (discreteGrad (u + t • d.1)) (discreteGrad d.1) =
      edgeInner (discreteGrad u) (discreteGrad d.1) + t * (gradNorm d.1) ^ 2 := by
    rw [edgeInner_grad_add_left, edgeInner_grad_smul_left, sq_gradNorm]
  have hfh_t : cellInner (fun p ↦ floryHugginsDeriv ((u + t • d.1) p)) d.1 =
      (meshSize N) ^ 2 * ∑ p : GridIdx N, floryHugginsDeriv (u p + t * d.1 p) * d.1 p := by
    rw [cellInner_def]
    simp
  rw [psdFirstVar_def, hinv_t, hgrad_t, hfh_t]

private lemma hasDerivAt_psdFirstVar_line {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ)
    (uPrev u : GridFun N) (d : MeanZeroGrid N) {t : ℝ} (ht : ∀ p, |u p + t * d.1 p| < 1) :
    HasDerivAt (fun s ↦ psdFirstVar θ₀ ε dt uPrev (u + s • d.1) d.1)
      (psdSecondVar ε dt (u + t • d.1) d.1 d.1) t := by
  have heq : (fun s ↦ psdFirstVar θ₀ ε dt uPrev (u + s • d.1) d.1) = fun s ↦
      psdFirstVar θ₀ ε dt uPrev u d.1 +
        s * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) +
        dt * ((meshSize N) ^ 2 * ∑ p : GridIdx N, floryHugginsDeriv (u p + s * d.1 p) * d.1 p) -
        dt * cellInner (fun p ↦ floryHugginsDeriv (u p)) d.1 := by
    ext s
    rw [psdFirstVar_line_expand, cellInner_def (fun p ↦ floryHugginsDeriv (u p + s * d.1 p))]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ psdFirstVar θ₀ ε dt uPrev u d.1 +
        s * (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2))
      (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2) t := by
    convert ((hasDerivAt_id' t).mul_const
      (hMinusOneInner d d + ε ^ 2 * dt * (gradNorm d.1) ^ 2)).const_add
      (psdFirstVar θ₀ ε dt uPrev u d.1) using 1
    ring
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ p : GridIdx N, floryHugginsDeriv (u p + s * d.1 p) * d.1 p)
      (∑ p : GridIdx N, (floryHugginsSecondDeriv (u p + t * d.1 p) * d.1 p) * d.1 p) t := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have harg : HasDerivAt (fun s : ℝ ↦ u p + s * d.1 p) (d.1 p) t := by
      convert ((hasDerivAt_id' t).mul_const (d.1 p)).const_add (u p) using 1
      ring
    have hp := abs_lt.mp (ht p)
    exact ((hasDerivAt_floryHugginsDeriv hp.1 hp.2).comp t harg).mul_const (d.1 p)
  have h2 := (hsum.const_mul ((meshSize N) ^ 2)).const_mul dt
  have htot := (h1.add h2).sub_const (dt * cellInner (fun p ↦ floryHugginsDeriv (u p)) d.1)
  convert htot using 1
  have hd_mean : toMeanZero d.1 = d :=
    Subtype.ext (toMeanZero_val_of_mean_zero ((mem_meanZeroGrid_iff d.1).mp d.2))
  have hinv : cellInner (weightedInvElliptic (unitEdgeCoeff N) (toMeanZero d.1)).1 d.1 =
      hMinusOneInner d d := by
    rw [hd_mean, cellInner_comm, ← hMinusOneInner_eq_cellInner]
  have hfh : cellInner (fun p ↦ floryHugginsSecondDeriv ((u + t • d.1) p) * d.1 p) d.1 =
      (meshSize N) ^ 2 * ∑ p : GridIdx N,
        (floryHugginsSecondDeriv (u p + t * d.1 p) * d.1 p) * d.1 p := by
    rw [cellInner_def]
    simp
  rw [psdSecondVar_def, hinv, hfh, sq_gradNorm]
  ring

/-- Theorem 4.6 (one-step energy contraction): when iterates $\phi^{(n)}$ and $\phi^{(n+1)}$ both
satisfy strict separation $1 \pm \phi^{(m)} \ge \epsilon_0 / 4$, the PSD energy error satisfies
$e_{n+1} \le (1 - (2 C_{\mathrm{UB}} C_{\mathrm{D2}})^{-1}) e_n$. -/
theorem psd_oneStep_contraction {N : ℕ} [NeZero N] {θ₀ ε dt ε₀ : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) (hε₀ : 0 < ε₀) {uPrev φ : GridFun N}
    (hφW : inAdmissibleSet uPrev φ) (hφ : ∀ p, |φ p| < 1)
    (hφ_crit : ∀ v : MeanZeroGrid N, psdFirstVar θ₀ ε dt uPrev φ v.1 = 0)
    (huPrev : ∀ p, |uPrev p| < 1) (n : ℕ)
    (hsep_n : ∀ p, ε₀ / 4 ≤ 1 + psdIter θ₀ ε dt uPrev n p ∧
      ε₀ / 4 ≤ 1 - psdIter θ₀ ε dt uPrev n p)
    (hsep_next : ∀ p, ε₀ / 4 ≤ 1 + psdIter θ₀ ε dt uPrev (n + 1) p ∧
      ε₀ / 4 ≤ 1 - psdIter θ₀ ε dt uPrev (n + 1) p) :
    psdEnergy θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev (n + 1)) - psdEnergy θ₀ ε dt uPrev φ ≤
      psdContractionRate ε₀ ε dt *
        (psdEnergy θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n) - psdEnergy θ₀ ε dt uPrev φ) := by
  let u := psdIter θ₀ ε dt uPrev n
  let uNext := psdIter θ₀ ε dt uPrev (n + 1)
  let d := psdSearchDir θ₀ ε dt uPrev u
  have huW : inAdmissibleSet uPrev u := psdIter_inAdmissibleSet θ₀ ε dt uPrev n
  have hu_bnd : ∀ p, |u p| < 1 := psdIter_linfNorm_lt_one hε hdt huPrev n
  by_cases hd0 : d = 0
  · have huNext_eq : uNext = u := by
      dsimp [uNext, u]
      rw [psdIter_succ, psdStep_def]
      change u + psdAlpha θ₀ ε dt uPrev u • d.1 = u
      rw [hd0, Submodule.coe_zero, smul_zero, add_zero]
    have hdual0 : psdDualNorm θ₀ ε dt uPrev u = 0 := by
      rw [psdDualNorm_eq_precondNorm hdt]
      change precondNorm ε dt d = 0
      rw [hd0, precondNorm_def, precondInner_zero_left, Real.sqrt_zero]
    have hub := (psdEnergy_sub_le_dualNorm_sq hε hdt huW hφW hu_bnd hφ hφ_crit).2
    have hconv1 := (psdEnergy_sub_le_dualNorm_sq hε hdt huW hφW hu_bnd hφ hφ_crit).1
    have hconv2 := psdEnergy_sub_ge_firstVar (θ₀ := θ₀) (ε := ε) (le_of_lt hdt)
      huW hφW (fun p ↦ le_of_lt (hu_bnd p)) hφ
    have hmean_uφ : gridMean (u - φ) = 0 := by
      have heq : u - φ = (u - uPrev) - (φ - uPrev) := by ext p; simp
      rw [heq, gridMean_sub, (inAdmissibleSet_iff _ _).mp huW,
        (inAdmissibleSet_iff _ _).mp hφW, sub_self]
    have hcrit0 : psdFirstVar θ₀ ε dt uPrev φ (u - φ) = 0 :=
      hφ_crit ⟨u - φ, (mem_meanZeroGrid_iff _).mpr hmean_uφ⟩
    rw [hdual0, zero_pow (by norm_num), mul_zero] at hub
    have he_n0 : psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ = 0 := by linarith
    change psdEnergy θ₀ ε dt uPrev uNext - psdEnergy θ₀ ε dt uPrev φ ≤
      psdContractionRate ε₀ ε dt * (psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ)
    rw [huNext_eq, he_n0, mul_zero]
  · let αbar := psdAlpha θ₀ ε dt uPrev u
    have hαbar_pos : 0 < αbar := psdAlpha_pos hε hdt hu_bnd huW hd0
    have huNext_eq : uNext = u + αbar • d.1 := by
      dsimp [uNext, αbar, d, u]
      rw [psdIter_succ, psdStep_def]
    have hseg_sep : ∀ t ∈ Set.Icc 0 αbar, ∀ p : GridIdx N,
        ε₀ / 4 ≤ 1 + (u p + t * d.1 p) ∧ ε₀ / 4 ≤ 1 - (u p + t * d.1 p) := by
      intro t ht p
      let s := t / αbar
      have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 (le_of_lt hαbar_pos), (div_le_one hαbar_pos).mpr ht.2⟩
      have hcomb : ∀ q : GridIdx N, (u + t • d.1) q =
          (1 - s) * psdIter θ₀ ε dt uPrev n q + s * psdIter θ₀ ε dt uPrev (n + 1) q := by
        intro q
        change u q + t * d.1 q = (1 - s) * u q + s * uNext q
        rw [huNext_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [s]
        field_simp [ne_of_gt hαbar_pos]
        ring
      exact sep_on_segment hsep_n hsep_next (fun q ↦ ⟨s, hs, hcomb q⟩) p
    have hseg_bnd : ∀ t ∈ Set.Icc 0 αbar, ∀ p : GridIdx N, |u p + t * d.1 p| < 1 :=
      fun t ht p ↦ abs_lt.mpr
        ⟨by linarith [(hseg_sep t ht p).1], by linarith [(hseg_sep t ht p).2]⟩
    let G : ℝ → ℝ := fun t ↦ psdEnergy θ₀ ε dt uPrev (u + t • d.1)
    let g : ℝ → ℝ := fun t ↦ psdFirstVar θ₀ ε dt uPrev (u + t • d.1) d.1
    have hg_deriv : ∀ t ∈ Set.Icc 0 αbar,
        HasDerivAt g (psdSecondVar ε dt (u + t • d.1) d.1 d.1) t :=
      fun t ht ↦ hasDerivAt_psdFirstVar_line θ₀ ε dt uPrev u d (hseg_bnd t ht)
    have hG_deriv : ∀ t ∈ Set.Icc 0 αbar, HasDerivAt G (g t) t :=
      fun t ht ↦ hasDerivAt_psdEnergy_line θ₀ ε dt uPrev u huW d (hseg_bnd t ht)
    have hg_cont : ContinuousOn g (Set.Icc 0 αbar) :=
      fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    have hG_cont : ContinuousOn G (Set.Icc 0 αbar) :=
      fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt
    have hg0 : g 0 = -(precondNorm ε dt d) ^ 2 := by
      dsimp [g]
      rw [zero_smul, add_zero]
      exact (psdFirstVar_psdSearchDir_eq hdt θ₀ ε uPrev u).1
    have hg_bar : g αbar = 0 := by
      dsimp [g]
      rw [← huNext_eq]
      exact psdIter_step_zero_deriv hε hdt huPrev n
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope g (fun t ↦ psdSecondVar ε dt (u + t • d.1) d.1 d.1)
        hαbar_pos hg_cont (fun t ht ↦ hg_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hξ_bnd := abs_psdSecondVar_le hε hdt hε₀
      (hseg_sep ξ ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩) d
    have hξ_bnd' : |psdSecondVar ε dt (u + ξ • d.1) d.1 d.1| ≤
        psdSecondVarConst ε₀ ε dt * (precondNorm ε dt d) ^ 2 := hξ_bnd
    have hnorm_pos : 0 < (precondNorm ε dt d) ^ 2 :=
      sq_pos_of_pos (precondNorm_pos_of_ne_zero ε hdt hd0)
    have hslope_eq : (g αbar - g 0) / (αbar - 0) = (precondNorm ε dt d) ^ 2 / αbar := by
      rw [hg_bar, hg0]
      ring
    have hcd2_pos : 0 < psdSecondVarConst ε₀ ε dt :=
      lt_trans zero_lt_one (one_lt_psdSecondVarConst hε₀ hε hdt)
    let αstar : ℝ := (psdSecondVarConst ε₀ ε dt)⁻¹
    have hαstar_pos : 0 < αstar := inv_pos.mpr hcd2_pos
    have hαstar_le : αstar ≤ αbar := by
      have h1 : (precondNorm ε dt d) ^ 2 / αbar ≤
          psdSecondVarConst ε₀ ε dt * (precondNorm ε dt d) ^ 2 := by
        rw [← hslope_eq, ← hξ_eq]
        exact le_trans (le_abs_self _) hξ_bnd'
      have h2 : (precondNorm ε dt d) ^ 2 ≤
          psdSecondVarConst ε₀ ε dt * (precondNorm ε dt d) ^ 2 * αbar := by
        rwa [div_le_iff₀ hαbar_pos] at h1
      have h3 : 1 ≤ psdSecondVarConst ε₀ ε dt * αbar := by
        nlinarith
      have hcancel : psdSecondVarConst ε₀ ε dt * αstar = 1 :=
        mul_inv_cancel₀ (ne_of_gt hcd2_pos)
      nlinarith
    let M : ℝ := psdSecondVarConst ε₀ ε dt * (precondNorm ε dt d) ^ 2
    let H : ℝ → ℝ := fun t ↦ G t - G 0 - t * g 0 - (t ^ 2 / 2) * M
    have hH_deriv : ∀ t ∈ Set.Icc 0 αstar, HasDerivAt H (g t - g 0 - t * M) t := by
      intro t ht
      have hG := hG_deriv t ⟨ht.1, le_trans ht.2 hαstar_le⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ s * g 0) (g 0) t := by
        convert (hasDerivAt_id' t).mul_const (g 0) using 1
        ring
      have hsq : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * M) (t * M) t := by
        have h := ((hasDerivAt_pow 2 t).div_const 2).mul_const M
        convert h using 1
        ring
      exact ((hG.sub_const (G 0)).sub hlin).sub hsq
    have hH_cont : ContinuousOn H (Set.Icc 0 αstar) :=
      fun t ht ↦ (hH_deriv t ht).continuousAt.continuousWithinAt
    have hH_nonpos_deriv : ∀ t ∈ Set.Ioo 0 αstar, g t - g 0 - t * M ≤ 0 := by
      intro t ht
      have hg_cont_t : ContinuousOn g (Set.Icc 0 t) := fun s hs ↦
        (hg_deriv s ⟨hs.1,
          le_trans hs.2 (le_trans (le_of_lt ht.2) hαstar_le)⟩).continuousAt.continuousWithinAt
      obtain ⟨η, hη_mem, hη_eq⟩ :=
        exists_hasDerivAt_eq_slope g (fun s ↦ psdSecondVar ε dt (u + s • d.1) d.1 d.1)
          ht.1 hg_cont_t (fun s hs ↦
            hg_deriv s ⟨le_of_lt hs.1,
              le_trans (le_of_lt hs.2) (le_trans (le_of_lt ht.2) hαstar_le)⟩)
      have hη_bnd := abs_psdSecondVar_le hε hdt hε₀
        (hseg_sep η ⟨le_of_lt hη_mem.1,
          le_trans (le_of_lt hη_mem.2) (le_trans (le_of_lt ht.2) hαstar_le)⟩) d
      have hη_bnd' : |psdSecondVar ε dt (u + η • d.1) d.1 d.1| ≤ M := hη_bnd
      have hslope : (g t - g 0) / (t - 0) ≤ M := by
        rw [← hη_eq]
        exact le_trans (le_abs_self _) hη_bnd'
      rw [sub_zero, div_le_iff₀ ht.1] at hslope
      linarith
    have hH_le_zero : H αstar ≤ 0 := by
      by_contra hgt
      have hH0 : H 0 = 0 := by simp [H]
      have hpos : H 0 < H αstar := by linarith
      obtain ⟨t, ht_mem, ht_eq⟩ :=
        exists_hasDerivAt_eq_slope H (fun s ↦ g s - g 0 - s * M)
          hαstar_pos hH_cont (fun s hs ↦ hH_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      have hslope_pos : 0 < (H αstar - H 0) / (αstar - 0) :=
        div_pos (by linarith) (by linarith)
      linarith [hH_nonpos_deriv t ht_mem]
    have hG_drop : G αstar - G 0 ≤
        -(1 / (2 * psdSecondVarConst ε₀ ε dt)) * (psdDualNorm θ₀ ε dt uPrev u) ^ 2 := by
      have hH_exp : G αstar - G 0 ≤ αstar * g 0 + (αstar ^ 2 / 2) * M := by
        dsimp [H] at hH_le_zero
        linarith
      have hdual_eq : (psdDualNorm θ₀ ε dt uPrev u) ^ 2 = (precondNorm ε dt d) ^ 2 := by
        rw [psdDualNorm_eq_precondNorm hdt]
      have hcancel : psdSecondVarConst ε₀ ε dt * αstar = 1 :=
        mul_inv_cancel₀ (ne_of_gt hcd2_pos)
      have hrhs : αstar * g 0 + (αstar ^ 2 / 2) * M =
          -(1 / (2 * psdSecondVarConst ε₀ ε dt)) * (psdDualNorm θ₀ ε dt uPrev u) ^ 2 := by
        rw [hg0, hdual_eq]
        dsimp [M]
        calc αstar * -((precondNorm ε dt d) ^ 2) +
              αstar ^ 2 / 2 * (psdSecondVarConst ε₀ ε dt * (precondNorm ε dt d) ^ 2)
            = (-αstar + (αstar / 2) * (psdSecondVarConst ε₀ ε dt * αstar)) *
                (precondNorm ε dt d) ^ 2 := by ring
          _ = (-αstar + (αstar / 2) * 1) * (precondNorm ε dt d) ^ 2 := by rw [hcancel]
          _ = -(1 / (2 * psdSecondVarConst ε₀ ε dt)) * (precondNorm ε dt d) ^ 2 := by
              dsimp [αstar]; ring
      linarith
    have hmin_le : G αbar ≤ G αstar := by
      dsimp [G]
      rw [← huNext_eq]
      exact psdIter_step_isMin hε hdt huPrev n fun p ↦
        le_of_lt (hseg_bnd αstar ⟨le_of_lt hαstar_pos, hαstar_le⟩ p)
    have he_diff : (psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ) -
        (psdEnergy θ₀ ε dt uPrev uNext - psdEnergy θ₀ ε dt uPrev φ) ≥
        (1 / (2 * psdSecondVarConst ε₀ ε dt)) * (psdDualNorm θ₀ ε dt uPrev u) ^ 2 := by
      have hG0 : G 0 = psdEnergy θ₀ ε dt uPrev u := by simp [G]
      have hGbar : G αbar = psdEnergy θ₀ ε dt uPrev uNext := by
        dsimp [G]; rw [← huNext_eq]
      linarith
    have hub := psdEnergy_sub_le_dualNorm_sq hε hdt huW hφW hu_bnd hφ hφ_crit
    have he_le : psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ ≤
        psdUpperConst ε dt * (psdDualNorm θ₀ ε dt uPrev u) ^ 2 :=
      le_trans hub.1 hub.2
    have hub_pos : 0 < psdUpperConst ε dt :=
      lt_of_lt_of_le (by norm_num) (two_le_psdUpperConst ε dt)
    have hdiv_le : (psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ) / psdUpperConst ε dt ≤
        (psdDualNorm θ₀ ε dt uPrev u) ^ 2 :=
      (div_le_iff₀' hub_pos).mpr he_le
    have hcoef_nn : 0 ≤ 1 / (2 * psdSecondVarConst ε₀ ε dt) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hcoef_nn
    have hcoef_eq : 1 / (2 * psdSecondVarConst ε₀ ε dt) *
        ((psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ) / psdUpperConst ε dt) =
        1 / (2 * psdUpperConst ε dt * psdSecondVarConst ε₀ ε dt) *
          (psdEnergy θ₀ ε dt uPrev u - psdEnergy θ₀ ε dt uPrev φ) := by ring
    rw [hcoef_eq] at hmul
    rw [psdContractionRate_def]
    linarith

/-- Theorem 4.6 (geometric energy convergence): under strict separation $1 \pm \phi^{(m)} \ge
\epsilon_0 / 4$ for all $0 \le m \le n$,
$e_n \le \left(1 - (2 C_{\mathrm{UB}} C_{\mathrm{D2}})^{-1}\right)^n e_0$. -/
theorem psd_energy_convergence {N : ℕ} [NeZero N] {θ₀ ε dt ε₀ : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) (hε₀ : 0 < ε₀) {uPrev φ : GridFun N}
    (hφW : inAdmissibleSet uPrev φ) (hφ : ∀ p, |φ p| < 1)
    (hφ_crit : ∀ v : MeanZeroGrid N, psdFirstVar θ₀ ε dt uPrev φ v.1 = 0)
    (huPrev : ∀ p, |uPrev p| < 1) (n : ℕ)
    (hsep : ∀ m ≤ n, ∀ p, ε₀ / 4 ≤ 1 + psdIter θ₀ ε dt uPrev m p ∧
      ε₀ / 4 ≤ 1 - psdIter θ₀ ε dt uPrev m p) :
    psdEnergy θ₀ ε dt uPrev (psdIter θ₀ ε dt uPrev n) - psdEnergy θ₀ ε dt uPrev φ ≤
      (psdContractionRate ε₀ ε dt) ^ n *
        (psdEnergy θ₀ ε dt uPrev uPrev - psdEnergy θ₀ ε dt uPrev φ) := by
  induction n with
  | zero =>
    simp [psdIter_zero]
  | succ k ih =>
    have hk_sep : ∀ m ≤ k, ∀ p, ε₀ / 4 ≤ 1 + psdIter θ₀ ε dt uPrev m p ∧
        ε₀ / 4 ≤ 1 - psdIter θ₀ ε dt uPrev m p :=
      fun m hm ↦ hsep m (Nat.le_succ_of_le hm)
    have hih := ih hk_sep
    have hstep := psd_oneStep_contraction hε hdt hε₀ hφW hφ hφ_crit huPrev k
      (hsep k (Nat.le_succ k)) (hsep (k + 1) le_rfl)
    have hrate := (psdContractionRate_pos_and_lt_one hε₀ hε hdt).1
    have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt hrate)
    rw [pow_succ']
    linarith

end Papers.arxiv_2401_16316
