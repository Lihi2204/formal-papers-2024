module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Tong Zhang,
   Gaojie Chen, Ju Liu, P. C. Ching, "An Efficient Sum-Rate Maximization Algorithm for Fluid
   Antenna-Assisted ISAC System", arXiv:2405.06516 (v3), https://arxiv.org/abs/2405.06516.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_06516.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WMMSE Reformulation, Closed-Form Projections, and Proximal Distance Algorithm

Formalization of Section III, Section III-A, and Appendix A from
Qian Zhang, Mingjie Shao, Tong Zhang, Gaojie Chen, Ju Liu, and P. C. Ching,
*An Efficient Sum-Rate Maximization Algorithm for Fluid Antenna-Assisted ISAC System*,
`arXiv:2405.06516v3`.

## Main declarations

- `Papers.arxiv_2405_06516.wmmseObj`, `Papers.arxiv_2405_06516.wmmseOptU`, and
  `Papers.arxiv_2405_06516.wmmseOptRho`: WMMSE surrogate objective and closed-form updates
  (Eqs. (6)–(7d) and unnumbered closed-form updates at `CL2024_FA.tex:195-200`).
- `Papers.arxiv_2405_06516.wmmseObj_le_of_wmmseOptU`,
  `Papers.arxiv_2405_06516.wmmseObj_le_of_wmmseOptRho`, and
  `Papers.arxiv_2405_06516.wmmseObj_opt_eq_sumRate`: global block optimality of
  $(u^{\ell+1}, \rho^{\ell+1})$ and exact equivalence with multiuser sum rate.
- `Papers.arxiv_2405_06516.projBsPower` and `Papers.arxiv_2405_06516.projBsPower_isBestApprox`:
  closed-form Euclidean projection onto $\mathcal{C}_{\mathsf{BS}}$ and its optimality.
- `Papers.arxiv_2405_06516.woodburyRankOneInv`,
  `Papers.arxiv_2405_06516.woodbury_rankOne_mul`,
  `Papers.arxiv_2405_06516.projProbingRankOne`,
  `Papers.arxiv_2405_06516.projProbingRankOne_kkt`,
  `Papers.arxiv_2405_06516.projProbingRankOne_isBestApprox`, and
  `Papers.arxiv_2405_06516.projProbingRankOne_orthogonal_singular`: Appendix A closed-form
  Euclidean projection onto $\mathcal{C}_t$ and KKT singularity at $S(\boldsymbol{\xi}) = 0$.
- `Papers.arxiv_2405_06516.pdaSurrogateObj`, `Papers.arxiv_2405_06516.pdaClosedFormUpdate`,
  `Papers.arxiv_2405_06516.pdaClosedFormUpdate_isGlobalMin`,
  `Papers.arxiv_2405_06516.pdaStep`,
  `Papers.arxiv_2405_06516.wmmseObj_eq_quadForm`,
  `Papers.arxiv_2405_06516.pdaPenalizedObj_le_pdaSurrogateUpperBound`, and
  `Papers.arxiv_2405_06516.pda_bsum_block_descent`: PDA quadratic surrogate,
  closed-form global minimizer (Eq. (11)), Algorithm 1 iteration (`pdaStep`), exact
  quadratic-form bridge, distance majorization (Eq. (9)), and monotone 3-block BSUM descent
  (see `BsumAlgorithm.lean` for `probingDistSq`, extrapolated `pdaStep` theorems,
  `pdaExactPenalizedObj`, and the 4-block BSUM–EPG outer cycle).

## Source correspondence

- `CL2024_FA.tex:172-201` (`op:WMMSE`, `eq:BCD`): WMMSE objective and closed-form
  $(u_k^{\ell+1}, \rho_k^{\ell+1})$ updates.
- `CL2024_FA.tex:211-248` (`op:pri_proj`, `eq:dis_maj_w`): penalized PDA objective, distance
  majorization, and closed-form projections $\tilde{\mathbf{w}}_{\mathsf{BS}}$ and
  $\tilde{\mathbf{w}}_t$.
- `CL2024_FA.tex:257-282` (`op:pda`, Algorithm 1): unconstrained PDA quadratic surrogate,
  closed-form update, and extrapolated PDA step.
- `CL2024_FA.tex:475-508` (Appendix A, `op:projection`, `solution`): KKT and Woodbury derivation
  of $\Pi_{\mathcal{C}_t}(\boldsymbol{\xi})$.

## Formalization notes

- `CL2024_FA.tex:182-184` (`op:WMMSE`): the printed formula writes
  $\mathbf{A}(\mathbf{t}) = \sum_{k=1}^K \rho_k |u_k|^2 \mathbf{h}_k \mathbf{h}_k^{\mathrm{H}} +
  \sigma_k^2$ (adding scalar $\sigma_k^2$ to an $M \times M$ matrix and omitting
  $\sum_{k=1}^K \rho_k(1 + |u_k|^2 \sigma_k^2)$ in $\mathcal{F}$); we define `wmmseObj` via the
  exact weighted MSE expansion and `wmmseMatrixA` without the extraneous matrix noise term so
  that Eqs. (7a)–(7d), the unnumbered $(u, \rho)$ updates (`CL2024_FA.tex:195-200`), Eq. (11),
  and `wmmseObj_opt_eq_sumRate` hold identically.
- `CL2024_FA.tex:244-248` and `496-507` (Eqs. (17)–(18)): when
  $S(\boldsymbol{\xi}) = \sum_{k=1}^K |\mathbf{a}^{\mathrm{H}} \boldsymbol{\xi}_k|^2 = 0$,
  Eq. (18) gives $\mu = 1/\|\mathbf{a}\|_2^2$, making
  $\mathbf{I} - \mu \mathbf{a}\mathbf{a}^{\mathrm{H}}$ singular ($1 - \mu \|\mathbf{a}\|_2^2 = 0$,
  proved in `projProbingRankOne_orthogonal_singular`); `projProbingRankOne_kkt` and
  `projProbingRankOne_isBestApprox` record the sharp $S(\boldsymbol{\xi}) > 0$ hypothesis, while
  `probingDistSq` and `pdaExactPenalizedObj` (in `BsumAlgorithm.lean`) capture the exact geometric
  squared distance $\mathrm{dist}^2(\mathbf{w}, \mathcal{C}_t)$ for all $\mathbf{w}$ including
  $S(\mathbf{w}) = 0$.
-/

public section

namespace Papers.arxiv_2405_06516

open scoped ComplexConjugate Matrix

/-! ### WMMSE surrogate objective and closed-form $(u, \rho)$ updates -/

/-- WMMSE auxiliary objective
$\sum_{k=1}^K \left[ \rho_k \left( |1 - u_k^* \mathbf{h}_k^{\mathrm{H}} \mathbf{w}_k|^2 +
\sum_{i \ne k} |u_k^* \mathbf{h}_k^{\mathrm{H}} \mathbf{w}_i|^2 + |u_k|^2 \sigma_k^2 \right) -
\log \rho_k \right]$. -/
@[expose] noncomputable def wmmseObj {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K,
    (rho k * (‖1 - star (u k) * inner ℂ (h k) (w k)‖ ^ 2 +
      (∑ i ∈ Finset.univ.erase k, ‖star (u k) * inner ℂ (h k) (w i)‖ ^ 2) +
      Complex.normSq (u k) * sigmaSq k) - Real.log (rho k))

/-- Closed-form WMMSE receiver equalizer update
$u_k^{\ell+1} = \frac{\mathbf{h}_k^{\mathrm{H}} \mathbf{w}_k}
{\sum_{i=1}^K |\mathbf{h}_k^{\mathrm{H}} \mathbf{w}_i|^2 + \sigma_k^2}$. -/
@[expose] noncomputable def wmmseOptU {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) : ℂ :=
  inner ℂ (h k) (w k) /
    (((∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k : ℝ) : ℂ)

/-- Closed-form WMMSE weight update
$\rho_k^{\ell+1} = \frac{1}{1 - (u_k^{\ell+1})^* \mathbf{h}_k^{\mathrm{H}} \mathbf{w}_k}$. -/
@[expose] noncomputable def wmmseOptRho {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) : ℝ :=
  let denom := (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k
  denom / ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k)

/-- Equivalence between `wmmseOptRho` and the paper's complex expression
$\frac{1}{1 - (u_k^{\ell+1})^* \mathbf{h}_k^{\mathrm{H}} \mathbf{w}_k}$, together with
$\rho_k^{\ell+1} = 1 + \gamma_k > 0$. -/
theorem wmmseOptRho_eq_one_add_sinr {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    wmmseOptRho h sigmaSq w k = 1 + userSinr h sigmaSq w k ∧
      0 < wmmseOptRho h sigmaSq w k ∧
      ((wmmseOptRho h sigmaSq w k : ℝ) : ℂ) =
        1 / (1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)) := by
  let interf := (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k
  let sig := ‖inner ℂ (h k) (w k)‖ ^ 2
  have hinterf_pos : 0 < interf := by
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hsigma k]
  have hsplit : (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k = sig + interf := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    dsimp [sig, interf]
    ring
  have hdenom_pos : 0 < sig + interf := by
    have : 0 ≤ sig := sq_nonneg _
    linarith
  have hrho_eq : wmmseOptRho h sigmaSq w k = 1 + userSinr h sigmaSq w k := by
    dsimp [wmmseOptRho]
    rw [userSinr_def, hsplit]
    dsimp [sig, interf] at *
    field_simp [ne_of_gt hinterf_pos]
    ring
  refine ⟨hrho_eq, ?_, ?_⟩
  · rw [hrho_eq]
    linarith [userSinr_nonneg h hsigma w k]
  · dsimp [wmmseOptRho, wmmseOptU]
    rw [hsplit]
    have hconj : starRingEnd ℂ (inner ℂ (h k) (w k)) * inner ℂ (h k) (w k) = ((sig : ℝ) : ℂ) := by
      dsimp [sig]
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hden_ne : (((sig + interf : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast ne_of_gt hdenom_pos
    have hstar_div :
        (starRingEnd ℂ) (inner ℂ (h k) (w k) / (((sig + interf : ℝ) : ℂ))) =
          (starRingEnd ℂ) (inner ℂ (h k) (w k)) / (((sig + interf : ℝ) : ℂ)) := by
      rw [map_div₀, Complex.conj_ofReal]
    change (((sig + interf : ℝ) / interf : ℝ) : ℂ) =
      1 / (1 - (starRingEnd ℂ) (inner ℂ (h k) (w k) / (((sig + interf : ℝ) : ℂ))) *
        inner ℂ (h k) (w k))
    rw [hstar_div, div_mul_eq_mul_div, hconj]
    have h1 : (1 : ℂ) - ((sig : ℝ) : ℂ) / ((sig + interf : ℝ) : ℂ) =
        ((interf : ℝ) : ℂ) / ((sig + interf : ℝ) : ℂ) := by
      rw [one_sub_div hden_ne]
      push_cast
      ring
    rw [h1, one_div_div]
    push_cast
    rfl

/-- Global optimality of $u_k^{\ell+1}$ for fixed $(\mathbf{w}, \boldsymbol{\rho})$ with
$\rho_k \ge 0$ and $\sigma_k^2 > 0$. -/
theorem wmmseObj_le_of_wmmseOptU {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ)
    {rho : Fin K → ℝ} (hrho : ∀ k, 0 ≤ rho k) :
    wmmseObj h sigmaSq w (wmmseOptU h sigmaSq w) rho ≤ wmmseObj h sigmaSq w u rho := by
  dsimp [wmmseObj]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  suffices hmse :
      ‖1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2) +
        Complex.normSq (wmmseOptU h sigmaSq w k) * sigmaSq k ≤
      ‖1 - star (u k) * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖star (u k) * inner ℂ (h k) (w i)‖ ^ 2) +
        Complex.normSq (u k) * sigmaSq k by
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hmse (hrho k)) _
  let D := (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k
  have hD_pos : 0 < D := by
    have hsum : 0 ≤ ∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hsigma k]
  have hexpand : ∀ z : ℂ,
      ‖1 - star z * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖star z * inner ℂ (h k) (w i)‖ ^ 2) +
        Complex.normSq z * sigmaSq k =
      D * Complex.normSq (z - wmmseOptU h sigmaSq w k) +
        (1 - ‖inner ℂ (h k) (w k)‖ ^ 2 / D) := by
    intro z
    have hsum_all :
        ‖1 - star z * inner ℂ (h k) (w k)‖ ^ 2 +
          (∑ i ∈ Finset.univ.erase k, ‖star z * inner ℂ (h k) (w i)‖ ^ 2) =
        1 - 2 * (star z * inner ℂ (h k) (w k)).re +
          Complex.normSq z * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) := by
      have h1 : ‖1 - star z * inner ℂ (h k) (w k)‖ ^ 2 =
          1 - 2 * (star z * inner ℂ (h k) (w k)).re +
            Complex.normSq z * ‖inner ℂ (h k) (w k)‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
          Complex.normSq_mul, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.star_def, Complex.normSq_conj]
        ring
      have h2 : ∑ i ∈ Finset.univ.erase k, ‖star z * inner ℂ (h k) (w i)‖ ^ 2 =
          Complex.normSq z * ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 := by
        simp_rw [norm_mul, mul_pow, norm_star, ← Complex.normSq_eq_norm_sq, ← Finset.mul_sum]
      rw [h1, h2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      ring
    rw [hsum_all]
    dsimp [wmmseOptU]
    simp only [starRingEnd_apply]
    rw [Complex.normSq_sub, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
    have hre : (z * (starRingEnd ℂ) (inner ℂ (h k) (w k) / ((D : ℝ) : ℂ))).re =
        ((starRingEnd ℂ) z * inner ℂ (h k) (w k)).re / D := by
      have hsd : (starRingEnd ℂ) (inner ℂ (h k) (w k) / ((D : ℝ) : ℂ)) =
          (starRingEnd ℂ) (inner ℂ (h k) (w k)) / ((D : ℝ) : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal]
      rw [hsd, ← mul_div_assoc, Complex.div_ofReal_re]
      have hconj_re : (z * (starRingEnd ℂ) (inner ℂ (h k) (w k))).re =
          ((starRingEnd ℂ) z * inner ℂ (h k) (w k)).re := by
        rw [← Complex.conj_re (z * (starRingEnd ℂ) (inner ℂ (h k) (w k))), map_mul,
          Complex.conj_conj, mul_comm]
      rw [hconj_re]
    rw [hre, Complex.normSq_eq_norm_sq, Complex.star_def]
    dsimp [D] at *
    field_simp [ne_of_gt hD_pos]
    ring
  rw [hexpand (wmmseOptU h sigmaSq w k), hexpand (u k), sub_self, Complex.normSq_zero]
  nlinarith [Complex.normSq_nonneg (u k - wmmseOptU h sigmaSq w k)]

private theorem wmmse_mse_at_optU {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    ‖1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 +
      (∑ i ∈ Finset.univ.erase k, ‖star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2) +
      Complex.normSq (wmmseOptU h sigmaSq w k) * sigmaSq k =
    (wmmseOptRho h sigmaSq w k)⁻¹ := by
  let D := (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k
  let interf := (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k
  have hinterf_pos : 0 < interf := by
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hsigma k]
  have hD_eq : D = ‖inner ℂ (h k) (w k)‖ ^ 2 + interf := by
    dsimp [D, interf]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    ring
  have hD_pos : 0 < D := by
    have : 0 ≤ ‖inner ℂ (h k) (w k)‖ ^ 2 := sq_nonneg _
    linarith
  have hsum_all :
      ‖1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2) =
      1 - 2 * (star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)).re +
        Complex.normSq (wmmseOptU h sigmaSq w k) * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) := by
    have h1 : ‖1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 =
        1 - 2 * (star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)).re +
          Complex.normSq (wmmseOptU h sigmaSq w k) * ‖inner ℂ (h k) (w k)‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
        Complex.normSq_mul, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.star_def, Complex.normSq_conj]
      ring
    have h2 : ∑ i ∈ Finset.univ.erase k,
          ‖star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2 =
        Complex.normSq (wmmseOptU h sigmaSq w k) *
          ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 := by
      simp_rw [norm_mul, mul_pow, norm_star, ← Complex.normSq_eq_norm_sq, ← Finset.mul_sum]
    rw [h1, h2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    ring
  rw [hsum_all]
  dsimp [wmmseOptU, wmmseOptRho]
  rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
  simp only [starRingEnd_apply]
  have hre : ((starRingEnd ℂ) (inner ℂ (h k) (w k) / ((D : ℝ) : ℂ)) * inner ℂ (h k) (w k)).re =
      ‖inner ℂ (h k) (w k)‖ ^ 2 / D := by
    have hsd : (starRingEnd ℂ) (inner ℂ (h k) (w k) / ((D : ℝ) : ℂ)) =
        (starRingEnd ℂ) (inner ℂ (h k) (w k)) / ((D : ℝ) : ℂ) := by
      rw [map_div₀, Complex.conj_ofReal]
    rw [hsd, div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, Complex.div_ofReal_re,
      Complex.ofReal_re]
  change 1 - 2 * ((starRingEnd ℂ) (inner ℂ (h k) (w k) / ((D : ℝ) : ℂ)) *
      inner ℂ (h k) (w k)).re +
      ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) +
      ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * sigmaSq k =
    (D / interf)⁻¹
  rw [hre, inv_div]
  have hfactor :
      ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) +
        ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * sigmaSq k =
      ‖inner ℂ (h k) (w k)‖ ^ 2 / D := by
    have : (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) + sigmaSq k = D := rfl
    calc ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) +
          ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * sigmaSq k
        = ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * D := by rw [← mul_add, this]
      _ = ‖inner ℂ (h k) (w k)‖ ^ 2 / D := by field_simp [ne_of_gt hD_pos]
  calc 1 - 2 * (‖inner ℂ (h k) (w k)‖ ^ 2 / D) +
        ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) +
        ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * sigmaSq k
      = 1 - 2 * (‖inner ℂ (h k) (w k)‖ ^ 2 / D) +
          (‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) +
            ‖inner ℂ (h k) (w k)‖ ^ 2 / (D * D) * sigmaSq k) := by ring
    _ = 1 - 2 * (‖inner ℂ (h k) (w k)‖ ^ 2 / D) + ‖inner ℂ (h k) (w k)‖ ^ 2 / D := by rw [hfactor]
    _ = interf / D := by
        rw [hD_eq]
        field_simp [ne_of_gt hD_pos, ne_of_gt hinterf_pos]
        ring

/-- Global optimality of $\rho_k^{\ell+1}$ at $u^{\ell+1}$ over $\boldsymbol{\rho} > 0$,
and exact equivalence between the optimal WMMSE value and $-\ln 2 \cdot R_{\mathrm{sum}}$. -/
theorem wmmseObj_opt_eq_sumRate {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    wmmseObj h sigmaSq w (wmmseOptU h sigmaSq w) (wmmseOptRho h sigmaSq w) =
      (K : ℝ) - Real.log 2 * sumRate h sigmaSq w := by
  dsimp [wmmseObj]
  rw [sumRate_def]
  have hterm : ∀ k : Fin K,
      wmmseOptRho h sigmaSq w k *
          (‖1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 +
            (∑ i ∈ Finset.univ.erase k,
              ‖star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2) +
            Complex.normSq (wmmseOptU h sigmaSq w k) * sigmaSq k) -
        Real.log (wmmseOptRho h sigmaSq w k) =
      1 - Real.log 2 * Real.logb 2 (1 + userSinr h sigmaSq w k) := by
    intro k
    obtain ⟨hrho_sinr, hrho_pos, _⟩ := wmmseOptRho_eq_one_add_sinr h hsigma w k
    have hmse := wmmse_mse_at_optU h hsigma w k
    rw [hmse, mul_inv_cancel₀ (ne_of_gt hrho_pos), hrho_sinr, Real.logb]
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    field_simp [hlog2]
  have hterm' : ∀ k : Fin K,
      wmmseOptRho h sigmaSq w k *
          (‖1 - (starRingEnd ℂ) (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 +
            (∑ i ∈ Finset.univ.erase k,
              ‖(starRingEnd ℂ) (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2) +
            Complex.normSq (wmmseOptU h sigmaSq w k) * sigmaSq k) -
        Real.log (wmmseOptRho h sigmaSq w k) =
      1 - Real.log 2 * Real.logb 2 (1 + userSinr h sigmaSq w k) := hterm
  simp_rw [hterm', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]

/-- Global optimality of $\rho^{\ell+1}$ at $u^{\ell+1}$ over all $\boldsymbol{\rho} > 0$. -/
theorem wmmseObj_le_of_wmmseOptRho {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) {rho : Fin K → ℝ} (hrho : ∀ k, 0 < rho k) :
    wmmseObj h sigmaSq w (wmmseOptU h sigmaSq w) (wmmseOptRho h sigmaSq w) ≤
      wmmseObj h sigmaSq w (wmmseOptU h sigmaSq w) rho := by
  dsimp [wmmseObj]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  obtain ⟨_, hopt_pos, _⟩ := wmmseOptRho_eq_one_add_sinr h hsigma w k
  have hmse := wmmse_mse_at_optU h hsigma w k
  change wmmseOptRho h sigmaSq w k *
      (‖1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2) +
        Complex.normSq (wmmseOptU h sigmaSq w k) * sigmaSq k) -
      Real.log (wmmseOptRho h sigmaSq w k) ≤
    rho k *
      (‖1 - star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖star (wmmseOptU h sigmaSq w k) * inner ℂ (h k) (w i)‖ ^ 2) +
        Complex.normSq (wmmseOptU h sigmaSq w k) * sigmaSq k) -
      Real.log (rho k)
  rw [hmse, mul_inv_cancel₀ (ne_of_gt hopt_pos)]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hrho k) hopt_pos)
  rw [Real.log_div (ne_of_gt (hrho k)) (ne_of_gt hopt_pos), div_eq_mul_inv] at hlog
  linarith

/-! ### Closed-form projections onto $\mathcal{C}_{\mathsf{BS}}$ and $\mathcal{C}_t$ (Appendix A) -/

/-- Total squared Euclidean norm $\sum_{k=1}^K \|\mathbf{w}_k\|_2^2$ of multiuser beamformers. -/
@[expose] noncomputable def beamformerEnergy {M K : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ k : Fin K, ‖w k‖ ^ 2

/-- Closed-form Euclidean projection $\Pi_{\mathcal{C}_{\mathsf{BS}}}(\mathbf{w})$ onto the
BS power-budget ball $\mathcal{C}_{\mathsf{BS}}$. -/
@[expose] noncomputable def projBsPower {M K : ℕ} (P_max : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : Fin K → EuclideanSpace ℂ (Fin M) :=
  if beamformerEnergy w ≤ P_max then w
  else fun k ↦ ((Real.sqrt P_max / Real.sqrt (beamformerEnergy w) : ℝ) : ℂ) • w k

/-- The projection $\Pi_{\mathcal{C}_{\mathsf{BS}}}(\mathbf{w})$ belongs to
$\mathcal{C}_{\mathsf{BS}}$ whenever $P_{\max} \ge 0$. -/
theorem projBsPower_mem {M K : ℕ} {P_max : ℝ} (hP : 0 ≤ P_max)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    projBsPower P_max w ∈ bsPowerSet P_max := by
  rw [mem_bsPowerSet_iff]
  dsimp [projBsPower]
  split_ifs with hle
  · exact hle
  · push Not at hle
    have hE_pos : 0 < beamformerEnergy w := lt_of_le_of_lt hP hle
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
    change (|Real.sqrt P_max / Real.sqrt (beamformerEnergy w)|) ^ 2 * beamformerEnergy w ≤ P_max
    rw [sq_abs, div_pow, Real.sq_sqrt hP, Real.sq_sqrt (le_of_lt hE_pos),
      div_mul_cancel₀ _ (ne_of_gt hE_pos)]

/-- Global optimality of $\Pi_{\mathcal{C}_{\mathsf{BS}}}(\mathbf{w})$: for any
$\mathbf{y} \in \mathcal{C}_{\mathsf{BS}}$,
$\sum_{k=1}^K \|\mathbf{w}_k - [\Pi_{\mathcal{C}_{\mathsf{BS}}}(\mathbf{w})]_k\|_2^2 \le
\sum_{k=1}^K \|\mathbf{w}_k - \mathbf{y}_k\|_2^2$. -/
theorem projBsPower_isBestApprox {M K : ℕ} {P_max : ℝ} (hP : 0 ≤ P_max)
    (w : Fin K → EuclideanSpace ℂ (Fin M))
    {y : Fin K → EuclideanSpace ℂ (Fin M)} (hy : y ∈ bsPowerSet P_max) :
    ∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2 ≤ ∑ k : Fin K, ‖w k - y k‖ ^ 2 := by
  rw [mem_bsPowerSet_iff] at hy
  dsimp [projBsPower]
  split_ifs with hle
  · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · push Not at hle
    have hE_pos : 0 < beamformerEnergy w := lt_of_le_of_lt hP hle
    let α := Real.sqrt P_max / Real.sqrt (beamformerEnergy w)
    have hα_sq : α ^ 2 * beamformerEnergy w = P_max := by
      dsimp [α]
      rw [div_pow, Real.sq_sqrt hP, Real.sq_sqrt (le_of_lt hE_pos),
        div_mul_cancel₀ _ (ne_of_gt hE_pos)]
    have hproj_dist : ∑ k : Fin K, ‖w k - ((α : ℝ) : ℂ) • w k‖ ^ 2 =
        (1 - α) ^ 2 * beamformerEnergy w := by
      have hsub : ∀ k : Fin K, ‖w k - ((α : ℝ) : ℂ) • w k‖ ^ 2 = (1 - α) ^ 2 * ‖w k‖ ^ 2 := by
        intro k
        have : w k - ((α : ℝ) : ℂ) • w k = (((1 - α : ℝ)) : ℂ) • w k := by
          push_cast
          rw [sub_smul, one_smul]
        rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hsub, ← Finset.mul_sum]
      rfl
    have hcs : ∑ k : Fin K, (inner ℂ (w k) (y k)).re ≤
        Real.sqrt (beamformerEnergy w) * Real.sqrt (beamformerEnergy y) := by
      have h1 : ∑ k : Fin K, (inner ℂ (w k) (y k)).re ≤
          ∑ k : Fin K, ‖w k‖ * ‖y k‖ :=
        Finset.sum_le_sum fun k _ ↦
          le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖w k‖) (fun k ↦ ‖y k‖)
      exact le_trans h1 h2
    have hy_expand : ∑ k : Fin K, ‖w k - y k‖ ^ 2 =
        beamformerEnergy w - 2 * ∑ k : Fin K, (inner ℂ (w k) (y k)).re +
          beamformerEnergy y := by
      simp_rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    change ∑ k : Fin K, ‖w k - ((α : ℝ) : ℂ) • w k‖ ^ 2 ≤ ∑ k : Fin K, ‖w k - y k‖ ^ 2
    rw [hproj_dist, hy_expand]
    have hE_eq : beamformerEnergy w = Real.sqrt (beamformerEnergy w) ^ 2 :=
      (Real.sq_sqrt (le_of_lt hE_pos)).symm
    have hy_nonneg : 0 ≤ beamformerEnergy y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hEy_eq : beamformerEnergy y = Real.sqrt (beamformerEnergy y) ^ 2 :=
      (Real.sq_sqrt hy_nonneg).symm
    have h_lhs : (1 - α) ^ 2 * beamformerEnergy w =
        (Real.sqrt (beamformerEnergy w) - Real.sqrt P_max) ^ 2 := by
      dsimp [α]
      have hsq_pos : Real.sqrt (beamformerEnergy w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hE_pos)
      calc (1 - Real.sqrt P_max / Real.sqrt (beamformerEnergy w)) ^ 2 * beamformerEnergy w
          = (1 - Real.sqrt P_max / Real.sqrt (beamformerEnergy w)) ^ 2 *
              Real.sqrt (beamformerEnergy w) ^ 2 := by rw [← hE_eq]
        _ = (Real.sqrt (beamformerEnergy w) - Real.sqrt P_max) ^ 2 := by
              field_simp [hsq_pos]
    have h_rhs_lb : (Real.sqrt (beamformerEnergy w) - Real.sqrt (beamformerEnergy y)) ^ 2 ≤
        beamformerEnergy w - 2 * ∑ k : Fin K, (inner ℂ (w k) (y k)).re + beamformerEnergy y := by
      have hsq : (Real.sqrt (beamformerEnergy w) - Real.sqrt (beamformerEnergy y)) ^ 2 =
          beamformerEnergy w -
            2 * (Real.sqrt (beamformerEnergy w) * Real.sqrt (beamformerEnergy y)) +
            beamformerEnergy y := by
        rw [sub_sq, ← hE_eq, ← hEy_eq]
        ring
      linarith
    have h_mono : (Real.sqrt (beamformerEnergy w) - Real.sqrt P_max) ^ 2 ≤
        (Real.sqrt (beamformerEnergy w) - Real.sqrt (beamformerEnergy y)) ^ 2 := by
      have hy_sqrt : Real.sqrt (beamformerEnergy y) ≤ Real.sqrt P_max := Real.sqrt_le_sqrt hy
      have hP_sqrt : Real.sqrt P_max ≤ Real.sqrt (beamformerEnergy w) :=
        Real.sqrt_le_sqrt (le_of_lt hle)
      have hy_sqrt_nn : 0 ≤ Real.sqrt (beamformerEnergy y) := Real.sqrt_nonneg _
      nlinarith
    linarith

/-- Directional probing energy $\sum_{k=1}^K |\mathbf{a}^{\mathrm{H}} \boldsymbol{\xi}_k|^2$. -/
@[expose] noncomputable def probingEnergy {M K : ℕ} (a : EuclideanSpace ℂ (Fin M))
    (xi : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ k : Fin K, ‖inner ℂ a (xi k)‖ ^ 2

/-- Definitional equation for `probingEnergy`. -/
theorem probingEnergy_def {M K : ℕ} (a : EuclideanSpace ℂ (Fin M))
    (xi : Fin K → EuclideanSpace ℂ (Fin M)) :
    probingEnergy a xi = ∑ k : Fin K, ‖inner ℂ a (xi k)‖ ^ 2 := rfl

/-- KKT dual multiplier $\mu$ in Appendix A (Eq. (18)):
$\mu = \frac{1}{\|\mathbf{a}\|_2^2} -
\sqrt{\frac{\sum_{k=1}^K |\mathbf{a}^{\mathrm{H}} \boldsymbol{\xi}_k|^2}
{\|\mathbf{a}\|_2^4 P_t}}$. -/
@[expose] noncomputable def probingDualVar {M K : ℕ} (a : EuclideanSpace ℂ (Fin M))
    (P_t : ℝ) (xi : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  1 / ‖a‖ ^ 2 - Real.sqrt (probingEnergy a xi / (‖a‖ ^ 4 * P_t))

/-- Woodbury rank-one inverse matrix
$\mathbf{I} + \frac{\mu}{1 - \mu \|\mathbf{a}\|_2^2} \mathbf{a} \mathbf{a}^{\mathrm{H}}$
from Appendix A (Eq. (17)). -/
@[expose] noncomputable def woodburyRankOneInv {M : ℕ}
    (a : EuclideanSpace ℂ (Fin M)) (mu : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  1 + ((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) • (Matrix.of fun m n ↦ a m * star (a n))

/-- Woodbury matrix identity for rank-one perturbations (Appendix A, Eq. (17)):
$$(\mathbf{I} - \mu \mathbf{a} \mathbf{a}^{\mathrm{H}})
\left(\mathbf{I} + \frac{\mu}{1 - \mu \|\mathbf{a}\|_2^2} \mathbf{a} \mathbf{a}^{\mathrm{H}}\right)
= \mathbf{I}.$$ -/
theorem woodbury_rankOne_mul {M : ℕ} (a : EuclideanSpace ℂ (Fin M)) {mu : ℝ}
    (hden : 1 - mu * ‖a‖ ^ 2 ≠ 0) :
    (1 - ((mu : ℝ) : ℂ) • (Matrix.of fun m n ↦ a m * star (a n))) *
      woodburyRankOneInv a mu = 1 := by
  let R : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun m n ↦ a m * star (a n)
  have hRR : R * R = ((‖a‖ ^ 2 : ℝ) : ℂ) • R := by
    ext m n
    simp only [R, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hnorm : ∑ k : Fin M, star (a k) * a k = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc ∑ k : Fin M, a m * star (a k) * (a k * star (a n))
        = a m * (∑ k : Fin M, star (a k) * a k) * star (a n) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * (a m * star (a n)) := by rw [hnorm]; ring
  dsimp [woodburyRankOneInv]
  change (1 - ((mu : ℝ) : ℂ) • R) * (1 + ((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) • R) = 1
  rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    hRR, smul_smul, smul_smul]
  have hcoeff :
      ((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) - ((mu : ℝ) : ℂ) -
        ((mu : ℝ) : ℂ) * ((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    have hdenC : (1 : ℂ) - (mu : ℂ) * ((‖a‖ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast hden
    field_simp [hdenC]
    ring
  calc 1 + ((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) • R -
        (((mu : ℝ) : ℂ) • R +
          (((mu : ℝ) : ℂ) * ((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) • R)
      = 1 + (((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) - ((mu : ℝ) : ℂ) -
          ((mu : ℝ) : ℂ) * ((mu / (1 - mu * ‖a‖ ^ 2) : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) • R := by
          module
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- Closed-form Euclidean projection $\Pi_{\mathcal{C}_t}(\boldsymbol{\xi})$ onto the
non-convex probing power constraint set
$\mathcal{C}_t = \{\mathbf{w} : \sum_{k=1}^K |\mathbf{a}^{\mathrm{H}} \mathbf{w}_k|^2 \ge P_t\}$
(Appendix A, Eq. (17)). -/
@[expose] noncomputable def projProbingRankOne {M K : ℕ} (a : EuclideanSpace ℂ (Fin M))
    (P_t : ℝ) (xi : Fin K → EuclideanSpace ℂ (Fin M)) :
    Fin K → EuclideanSpace ℂ (Fin M) :=
  if P_t ≤ probingEnergy a xi then xi
  else fun k ↦
    (WithLp.equiv 2 (Fin M → ℂ)).symm
      (woodburyRankOneInv a (probingDualVar a P_t xi) *ᵥ (xi k : Fin M → ℂ))

/-- When `P_t ≤ probingEnergy a xi`, `projProbingRankOne` returns `xi` unchanged. -/
theorem projProbingRankOne_of_le {M K : ℕ} (a : EuclideanSpace ℂ (Fin M))
    {P_t : ℝ} {xi : Fin K → EuclideanSpace ℂ (Fin M)} (h : P_t ≤ probingEnergy a xi) :
    projProbingRankOne a P_t xi = xi := by
  dsimp [projProbingRankOne]
  split_ifs
  rfl

/-- Helper formula for the projected vector in the active case $0 < S(\boldsymbol{\xi}) < P_t$:
$\mathbf{w}_k^\star = \boldsymbol{\xi}_k +
\frac{1}{\|\mathbf{a}\|_2^2}\left(\sqrt{\frac{P_t}{S(\boldsymbol{\xi})}} - 1\right)
(\mathbf{a}^{\mathrm{H}} \boldsymbol{\xi}_k) \mathbf{a}$. -/
theorem projProbingRankOne_active_eq {M K : ℕ} {a : EuclideanSpace ℂ (Fin M)} (ha : a ≠ 0)
    {P_t : ℝ} (hPt : 0 < P_t) {xi : Fin K → EuclideanSpace ℂ (Fin M)}
    (hS_pos : 0 < probingEnergy a xi) (hS_lt : probingEnergy a xi < P_t) (k : Fin K) :
    projProbingRankOne a P_t xi k =
      xi k + (((1 / ‖a‖ ^ 2) * (Real.sqrt (P_t / probingEnergy a xi) - 1) : ℝ) : ℂ) •
        (inner ℂ a (xi k) • a) := by
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
  have hnot : ¬ (P_t ≤ probingEnergy a xi) := not_le.mpr hS_lt
  dsimp [projProbingRankOne]
  rw [ite_eq_right (fun h ↦ absurd h hnot)]
  have hsqrt_eq : Real.sqrt (probingEnergy a xi / (‖a‖ ^ 4 * P_t)) =
      Real.sqrt (probingEnergy a xi / P_t) / ‖a‖ ^ 2 := by
    have : probingEnergy a xi / (‖a‖ ^ 4 * P_t) =
        (probingEnergy a xi / P_t) / (‖a‖ ^ 2) ^ 2 := by ring
    rw [this, Real.sqrt_div (div_nonneg (le_of_lt hS_pos) (le_of_lt hPt)),
      Real.sqrt_sq (le_of_lt ha_sq_pos)]
  have hden : 1 - probingDualVar a P_t xi * ‖a‖ ^ 2 = Real.sqrt (probingEnergy a xi / P_t) := by
    dsimp [probingDualVar]
    rw [hsqrt_eq]
    field_simp [ne_of_gt ha_sq_pos]
    ring
  have hcoeff : probingDualVar a P_t xi / (1 - probingDualVar a P_t xi * ‖a‖ ^ 2) =
      (1 / ‖a‖ ^ 2) * (Real.sqrt (P_t / probingEnergy a xi) - 1) := by
    rw [hden]
    dsimp [probingDualVar]
    rw [hsqrt_eq]
    have hinv_sqrt : (Real.sqrt (probingEnergy a xi / P_t))⁻¹ =
        Real.sqrt (P_t / probingEnergy a xi) := by
      rw [← Real.sqrt_inv, inv_div]
    have hsqrt_ne : Real.sqrt (probingEnergy a xi / P_t) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (div_pos hS_pos hPt))
    calc (1 / ‖a‖ ^ 2 - Real.sqrt (probingEnergy a xi / P_t) / ‖a‖ ^ 2) /
          Real.sqrt (probingEnergy a xi / P_t)
        = (1 / ‖a‖ ^ 2) * ((Real.sqrt (probingEnergy a xi / P_t))⁻¹ - 1) := by
            field_simp [ne_of_gt ha_sq_pos, hsqrt_ne]
      _ = (1 / ‖a‖ ^ 2) * (Real.sqrt (P_t / probingEnergy a xi) - 1) := by rw [hinv_sqrt]
  ext m
  change (woodburyRankOneInv a (probingDualVar a P_t xi) *ᵥ (xi k : Fin M → ℂ)) m =
    (xi k + (((1 / ‖a‖ ^ 2) * (Real.sqrt (P_t / probingEnergy a xi) - 1) : ℝ) : ℂ) •
      (inner ℂ a (xi k) • a)) m
  rw [show woodburyRankOneInv a (probingDualVar a P_t xi) =
      1 + ((probingDualVar a P_t xi / (1 - probingDualVar a P_t xi * ‖a‖ ^ 2) : ℝ) : ℂ) •
        (Matrix.of fun m n ↦ a m * star (a n)) from rfl,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, Matrix.of_apply, dotProduct,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_apply]
  rw [hcoeff]
  have hdot : ∑ n : Fin M, a m * star (a n) * xi k n =
      a m * ∑ n : Fin M, star (a n) * xi k n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hdot' : ∑ n : Fin M, star (a n) * xi k n = ∑ n : Fin M, xi k n * star (a n) :=
    Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hdot, hdot']
  ring

/-- KKT stationarity, primal feasibility, and complementary slackness (Appendix A, Eqs. (16)–(18))
for the closed-form projection $\Pi_{\mathcal{C}_t}(\boldsymbol{\xi})$. -/
theorem projProbingRankOne_kkt {M K : ℕ} {a : EuclideanSpace ℂ (Fin M)} (ha : a ≠ 0)
    {P_t : ℝ} (hPt : 0 < P_t) {xi : Fin K → EuclideanSpace ℂ (Fin M)}
    (hS_pos : 0 < probingEnergy a xi) (hS_lt : probingEnergy a xi < P_t) :
    let wStar := projProbingRankOne a P_t xi
    let mu := probingDualVar a P_t xi
    0 < mu ∧
      probingEnergy a wStar = P_t ∧
      ∀ k : Fin K, (wStar k - xi k) - ((mu : ℝ) : ℂ) • (inner ℂ a (wStar k) • a) = 0 := by
  intro wStar mu
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
  have hsqrt_eq : Real.sqrt (probingEnergy a xi / (‖a‖ ^ 4 * P_t)) =
      Real.sqrt (probingEnergy a xi / P_t) / ‖a‖ ^ 2 := by
    have : probingEnergy a xi / (‖a‖ ^ 4 * P_t) =
        (probingEnergy a xi / P_t) / (‖a‖ ^ 2) ^ 2 := by ring
    rw [this, Real.sqrt_div (div_nonneg (le_of_lt hS_pos) (le_of_lt hPt)),
      Real.sqrt_sq (le_of_lt ha_sq_pos)]
  have hsqrt_lt_one : Real.sqrt (probingEnergy a xi / P_t) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
    exact (div_lt_one hPt).mpr hS_lt
  have hmu_pos : 0 < mu := by
    dsimp [mu, probingDualVar]
    rw [hsqrt_eq]
    have : Real.sqrt (probingEnergy a xi / P_t) / ‖a‖ ^ 2 < 1 / ‖a‖ ^ 2 :=
      div_lt_div_of_pos_right hsqrt_lt_one ha_sq_pos
    linarith
  have hinner_wStar : ∀ k : Fin K,
      inner ℂ a (wStar k) =
        ((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ) * inner ℂ a (xi k) := by
    intro k
    dsimp [wStar]
    rw [projProbingRankOne_active_eq ha hPt hS_pos hS_lt k, inner_add_right, inner_smul_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    have h_real : (1 / ‖a‖ ^ 2 * (Real.sqrt (P_t / probingEnergy a xi) - 1)) * ‖a‖ ^ 2 =
        Real.sqrt (P_t / probingEnergy a xi) - 1 := by
      field_simp [ne_of_gt ha_sq_pos]
    have h_cplx :
        (((1 / ‖a‖ ^ 2 * (Real.sqrt (P_t / probingEnergy a xi) - 1) : ℝ) : ℂ) *
          ((‖a‖ : ℂ) ^ 2)) =
          ((Real.sqrt (P_t / probingEnergy a xi) - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
      exact_mod_cast h_real
    calc inner ℂ a (xi k) +
          (((1 / ‖a‖ ^ 2 * (Real.sqrt (P_t / probingEnergy a xi) - 1) : ℝ) : ℂ) *
            (inner ℂ a (xi k) * ((‖a‖ : ℂ) ^ 2)))
        = inner ℂ a (xi k) +
            ((((1 / ‖a‖ ^ 2 * (Real.sqrt (P_t / probingEnergy a xi) - 1) : ℝ) : ℂ) *
              ((‖a‖ : ℂ) ^ 2)) * inner ℂ a (xi k)) := by ring
      _ = inner ℂ a (xi k) +
            ((Real.sqrt (P_t / probingEnergy a xi) - 1 : ℝ) : ℂ) * inner ℂ a (xi k) := by
            rw [h_cplx]
      _ = ((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ) * inner ℂ a (xi k) := by
            push_cast; ring
  have hfeas : probingEnergy a wStar = P_t := by
    dsimp [probingEnergy]
    simp_rw [hinner_wStar, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (div_nonneg (le_of_lt hPt) (le_of_lt hS_pos)), ← Finset.mul_sum]
    change (P_t / probingEnergy a xi) * probingEnergy a xi = P_t
    exact div_mul_cancel₀ P_t (ne_of_gt hS_pos)
  refine ⟨hmu_pos, hfeas, fun k ↦ ?_⟩
  rw [hinner_wStar k]
  dsimp [wStar]
  rw [projProbingRankOne_active_eq ha hPt hS_pos hS_lt k]
  have hmu_eq : mu = (1 / ‖a‖ ^ 2) * (1 - Real.sqrt (probingEnergy a xi / P_t)) := by
    dsimp [mu, probingDualVar]
    rw [hsqrt_eq]
    ring
  rw [hmu_eq, add_sub_cancel_left]
  suffices hscalar :
      (((1 / ‖a‖ ^ 2) * (Real.sqrt (P_t / probingEnergy a xi) - 1) : ℝ) : ℂ) =
        (((1 / ‖a‖ ^ 2) * (1 - Real.sqrt (probingEnergy a xi / P_t)) : ℝ) : ℂ) *
          ((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ) by
    rw [hscalar, mul_smul, smul_smul]
    module
  push_cast
  have hprod : Real.sqrt (probingEnergy a xi / P_t) * Real.sqrt (P_t / probingEnergy a xi) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hS_pos) (le_of_lt hPt))]
    have hm : probingEnergy a xi / P_t * (P_t / probingEnergy a xi) = 1 := by
      field_simp [ne_of_gt hPt, ne_of_gt hS_pos]
    rw [hm, Real.sqrt_one]
  have hprodC : ((Real.sqrt (probingEnergy a xi / P_t) : ℝ) : ℂ) *
      ((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hprod
  calc (1 / ((‖a‖ : ℝ) : ℂ) ^ 2) * (((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ) - 1)
      = (1 / ((‖a‖ : ℝ) : ℂ) ^ 2) *
          (((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ) -
            ((Real.sqrt (probingEnergy a xi / P_t) : ℝ) : ℂ) *
              ((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ)) := by rw [hprodC]
    _ = (1 / ((‖a‖ : ℝ) : ℂ) ^ 2) * (1 - ((Real.sqrt (probingEnergy a xi / P_t) : ℝ) : ℂ)) *
          ((Real.sqrt (P_t / probingEnergy a xi) : ℝ) : ℂ) := by ring

/-- Global optimality of $\Pi_{\mathcal{C}_t}(\boldsymbol{\xi})$ over the non-convex probing
power set $\mathcal{C}_t$: for any $\mathbf{w}$ satisfying
$\sum_{k=1}^K |\mathbf{a}^{\mathrm{H}} \mathbf{w}_k|^2 \ge P_t$,
$\sum_{k=1}^K \|\boldsymbol{\xi}_k - [\Pi_{\mathcal{C}_t}(\boldsymbol{\xi})]_k\|_2^2 \le
\sum_{k=1}^K \|\boldsymbol{\xi}_k - \mathbf{w}_k\|_2^2$. -/
theorem projProbingRankOne_isBestApprox {M K : ℕ} {a : EuclideanSpace ℂ (Fin M)} (ha : a ≠ 0)
    {P_t : ℝ} (hPt : 0 < P_t) {xi : Fin K → EuclideanSpace ℂ (Fin M)}
    (hS_pos : 0 < probingEnergy a xi)
    {w : Fin K → EuclideanSpace ℂ (Fin M)} (hw : P_t ≤ probingEnergy a w) :
    ∑ k : Fin K, ‖xi k - projProbingRankOne a P_t xi k‖ ^ 2 ≤
      ∑ k : Fin K, ‖xi k - w k‖ ^ 2 := by
  by_cases hfe : P_t ≤ probingEnergy a xi
  · dsimp [projProbingRankOne]
    split_ifs
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · push Not at hfe
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
    have hproj_dist : ∑ k : Fin K, ‖xi k - projProbingRankOne a P_t xi k‖ ^ 2 =
        (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2 := by
      have hterm : ∀ k : Fin K,
          ‖xi k - projProbingRankOne a P_t xi k‖ ^ 2 =
            (Real.sqrt (P_t / probingEnergy a xi) - 1) ^ 2 / ‖a‖ ^ 2 * ‖inner ℂ a (xi k)‖ ^ 2 := by
        intro k
        rw [projProbingRankOne_active_eq ha hPt hS_pos hfe k, sub_add_cancel_left, norm_neg,
          norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
        field_simp [ne_of_gt ha_sq_pos]
      simp_rw [hterm, ← Finset.mul_sum]
      change (Real.sqrt (P_t / probingEnergy a xi) - 1) ^ 2 / ‖a‖ ^ 2 * probingEnergy a xi =
        (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2
      rw [Real.sqrt_div (le_of_lt hPt)]
      have hS_sq : Real.sqrt (probingEnergy a xi) ^ 2 = probingEnergy a xi :=
        Real.sq_sqrt (le_of_lt hS_pos)
      have hS_ne : Real.sqrt (probingEnergy a xi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS_pos)
      calc (Real.sqrt P_t / Real.sqrt (probingEnergy a xi) - 1) ^ 2 / ‖a‖ ^ 2 *
            probingEnergy a xi
          = ((Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) /
              Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2 *
              Real.sqrt (probingEnergy a xi) ^ 2 := by
              rw [hS_sq, div_sub_one hS_ne]
        _ = (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2 := by
              field_simp [hS_ne, ne_of_gt ha_sq_pos]
    have hcoord_lb : ∀ k : Fin K,
        (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2 / ‖a‖ ^ 2 ≤ ‖xi k - w k‖ ^ 2 := by
      intro k
      have hcs : ‖inner ℂ a (xi k - w k)‖ ≤ ‖a‖ * ‖xi k - w k‖ := norm_inner_le_norm _ _
      have hcs_sq : ‖inner ℂ a (xi k - w k)‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖xi k - w k‖ ^ 2 := by
        nlinarith [norm_nonneg (inner ℂ a (xi k - w k)), norm_nonneg a, norm_nonneg (xi k - w k)]
      have hrev1 : ‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖ ≤ ‖inner ℂ a (xi k - w k)‖ := by
        rw [inner_sub_right, norm_sub_rev]
        exact norm_sub_norm_le _ _
      have hrev2 : ‖inner ℂ a (xi k)‖ - ‖inner ℂ a (w k)‖ ≤ ‖inner ℂ a (xi k - w k)‖ := by
        rw [inner_sub_right]
        exact norm_sub_norm_le _ _
      have hrev_sq : (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2 ≤
          ‖inner ℂ a (xi k - w k)‖ ^ 2 := by
        nlinarith [norm_nonneg (inner ℂ a (xi k - w k))]
      rw [div_le_iff₀ ha_sq_pos]
      linarith
    have hsum_lb :
        (∑ k : Fin K, (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2) / ‖a‖ ^ 2 ≤
          ∑ k : Fin K, ‖xi k - w k‖ ^ 2 := by
      rw [div_le_iff₀ ha_sq_pos, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := hcoord_lb k
      rw [div_le_iff₀ ha_sq_pos] at hk
      linarith
    have hcs_cross :
        ∑ k : Fin K, ‖inner ℂ a (w k)‖ * ‖inner ℂ a (xi k)‖ ≤
          Real.sqrt (probingEnergy a w) * Real.sqrt (probingEnergy a xi) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun k ↦ ‖inner ℂ a (w k)‖) (fun k ↦ ‖inner ℂ a (xi k)‖)
    have hquad_w : (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 ≤
        (Real.sqrt (probingEnergy a w) - Real.sqrt (probingEnergy a xi)) ^ 2 := by
      have h1 : Real.sqrt (probingEnergy a xi) ≤ Real.sqrt P_t :=
        Real.sqrt_le_sqrt (le_of_lt hfe)
      have h2 : Real.sqrt P_t ≤ Real.sqrt (probingEnergy a w) := Real.sqrt_le_sqrt hw
      nlinarith
    have hsum_expand : ∑ k : Fin K, (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2 =
        probingEnergy a w - 2 * (∑ k : Fin K, ‖inner ℂ a (w k)‖ * ‖inner ℂ a (xi k)‖) +
          probingEnergy a xi := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rfl
    have hquad_expand : (Real.sqrt (probingEnergy a w) - Real.sqrt (probingEnergy a xi)) ^ 2 =
        probingEnergy a w - 2 * (Real.sqrt (probingEnergy a w) * Real.sqrt (probingEnergy a xi)) +
          probingEnergy a xi := by
      have hw_nonneg : 0 ≤ probingEnergy a w := le_trans (le_of_lt hPt) hw
      rw [sub_sq, Real.sq_sqrt hw_nonneg, Real.sq_sqrt (le_of_lt hS_pos)]
      ring
    rw [hproj_dist]
    refine le_trans (div_le_div_of_nonneg_right ?_ (le_of_lt ha_sq_pos)) hsum_lb
    rw [hsum_expand]
    linarith

/-- Singularity of Appendix A Eqs. (17)–(18) in the orthogonal case $S(\boldsymbol{\xi}) = 0$:
when $\mathbf{a} \ne \mathbf{0}$ and $\sum_{k=1}^K |\mathbf{a}^{\mathrm{H}} \boldsymbol{\xi}_k|^2
= 0$, Eq. (18) gives $\mu = 1 / \|\mathbf{a}\|_2^2$, making $1 - \mu \|\mathbf{a}\|_2^2 = 0$ and
$\mathbf{I} - \mu \mathbf{a}\mathbf{a}^{\mathrm{H}}$ singular. -/
theorem projProbingRankOne_orthogonal_singular {M K : ℕ} {a : EuclideanSpace ℂ (Fin M)}
    (ha : a ≠ 0) (P_t : ℝ) {xi : Fin K → EuclideanSpace ℂ (Fin M)}
    (hS_zero : probingEnergy a xi = 0) :
    1 - probingDualVar a P_t xi * ‖a‖ ^ 2 = 0 := by
  have ha_sq_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  dsimp [probingDualVar]
  rw [hS_zero, zero_div, Real.sqrt_zero, sub_zero, div_mul_cancel₀ 1 ha_sq_ne, sub_self]

/-- Unconstrained PDA quadratic surrogate objective (Eq. (10)):
$$\mathcal{L}_{\mathrm{PDA}}(\mathbf{w}) =
\sum_{k=1}^K \left[ \mathbf{w}_k^{\mathrm{H}} \mathbf{A} \mathbf{w}_k -
2\mathscr{R}\{\mathbf{b}_k^{\mathrm{H}} \mathbf{w}_k\} +
\bar{\rho}\left(\|\mathbf{w}_k - [\tilde{\mathbf{w}}_{\mathsf{BS}}]_k\|_2^2 +
\|\mathbf{w}_k - [\tilde{\mathbf{w}}_t]_k\|_2^2\right) \right].$$ -/
@[expose] noncomputable def pdaSurrogateObj {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b w_bs w_t : Fin K → EuclideanSpace ℂ (Fin M)) (rhoBar : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∑ k : Fin K,
    ((star (w k : Fin M → ℂ) ⬝ᵥ (A *ᵥ (w k : Fin M → ℂ))).re -
      2 * (inner ℂ (b k) (w k)).re +
      rhoBar * (‖w k - w_bs k‖ ^ 2 + ‖w k - w_t k‖ ^ 2))

/-- Closed-form PDA beamformer update (Eq. (11)):
$\mathbf{w}_k^\star = (\mathbf{A} + 2\bar{\rho}\mathbf{I})^{-1}
\left[\bar{\rho}([\tilde{\mathbf{w}}_{\mathsf{BS}}]_k +
[\tilde{\mathbf{w}}_t]_k) + \mathbf{b}_k\right]$. -/
@[expose] noncomputable def pdaClosedFormUpdate {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b w_bs w_t : Fin K → EuclideanSpace ℂ (Fin M)) (rhoBar : ℝ) :
    Fin K → EuclideanSpace ℂ (Fin M) :=
  let P := A + ((2 * rhoBar : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  fun k ↦
    let rhs := ((rhoBar : ℝ) : ℂ) • (w_bs k + w_t k) + b k
    (WithLp.equiv 2 (Fin M → ℂ)).symm (P⁻¹ *ᵥ (rhs : Fin M → ℂ))

/-- Strong convexity / positive definiteness of $\mathbf{A} + 2\bar{\rho}\mathbf{I}$ when
$\mathbf{A}$ is positive semidefinite and $\bar{\rho} > 0$, implying invertibility. -/
theorem pdaMatrix_isUnit {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA_psd : ∀ x : Fin M → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re)
    {rhoBar : ℝ} (hrho : 0 < rhoBar) :
    IsUnit (A + ((2 * rhoBar : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hquad_zero :
      (star v ⬝ᵥ ((A + ((2 * rhoBar : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ v)).re = 0 := by
    rw [hv_mul, dotProduct_zero, Complex.zero_re]
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hquad_zero
  have hstar_v : (star v ⬝ᵥ v).re = ∑ m : Fin M, ‖v m‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hstar_v] at hquad_zero
  have hv_sum_pos : 0 < ∑ m : Fin M, ‖v m‖ ^ 2 := by
    obtain ⟨m0, hm0⟩ := Function.ne_iff.mp hv_ne
    refine Finset.sum_pos' (fun m _ ↦ sq_nonneg _) ⟨m0, Finset.mem_univ m0, ?_⟩
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hm0)
  nlinarith [hA_psd v]

/-- Global optimality of the closed-form PDA beamformer update (Eq. (11)): when $\mathbf{A}$ is
Hermitian positive semidefinite and $\bar{\rho} > 0$, $\mathbf{w}^\star$ globally minimizes
`pdaSurrogateObj` over all $\mathbf{w} \in (\mathbb{C}^M)^K$. -/
theorem pdaClosedFormUpdate_isGlobalMin {M K : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA_herm : A.IsHermitian) (hA_psd : ∀ x : Fin M → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re)
    (b w_bs w_t : Fin K → EuclideanSpace ℂ (Fin M)) {rhoBar : ℝ} (hrho : 0 < rhoBar)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) :
    pdaSurrogateObj A b w_bs w_t rhoBar (pdaClosedFormUpdate A b w_bs w_t rhoBar) ≤
      pdaSurrogateObj A b w_bs w_t rhoBar w := by
  dsimp [pdaSurrogateObj]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let P := A + ((2 * rhoBar : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hP_unit : IsUnit P := pdaMatrix_isUnit hA_psd hrho
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA_herm.eq,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  let rhs : EuclideanSpace ℂ (Fin M) := ((rhoBar : ℝ) : ℂ) • (w_bs k + w_t k) + b k
  let wStar : EuclideanSpace ℂ (Fin M) := pdaClosedFormUpdate A b w_bs w_t rhoBar k
  have hPw : P *ᵥ (wStar : Fin M → ℂ) = (rhs : Fin M → ℂ) := by
    change P *ᵥ (P⁻¹ *ᵥ (rhs : Fin M → ℂ)) = (rhs : Fin M → ℂ)
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit),
      Matrix.one_mulVec]
  let d : Fin M → ℂ := (w k : Fin M → ℂ) - (wStar : Fin M → ℂ)
  have hd_psd : 0 ≤ (star d ⬝ᵥ (P *ᵥ d)).re := by
    simp only [P, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hstar_d : (star d ⬝ᵥ d).re = ∑ m : Fin M, ‖d m‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hstar_d]
    have hsum_nonneg : 0 ≤ ∑ m : Fin M, ‖d m‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [hA_psd d]
  have hcross : (star d ⬝ᵥ (P *ᵥ (wStar : Fin M → ℂ))).re =
      (star (wStar : Fin M → ℂ) ⬝ᵥ (P *ᵥ d)).re := by
    have h1 : star d ⬝ᵥ (P *ᵥ (wStar : Fin M → ℂ)) =
        star (star (wStar : Fin M → ℂ) ⬝ᵥ (P *ᵥ d)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      have hPn : star (P n m) = P m n := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hP_herm m) n
      rw [← hPn, star_star]
      ring
    rw [h1, Complex.star_def, Complex.conj_re]
  have hP_quad : (star (w k : Fin M → ℂ) ⬝ᵥ (P *ᵥ (w k : Fin M → ℂ))).re =
      (star (wStar : Fin M → ℂ) ⬝ᵥ (P *ᵥ (wStar : Fin M → ℂ))).re +
        2 * (star d ⬝ᵥ (rhs : Fin M → ℂ)).re + (star d ⬝ᵥ (P *ᵥ d)).re := by
    have hw_eq : (w k : Fin M → ℂ) = (wStar : Fin M → ℂ) + d := by dsimp [d]; abel
    rw [hw_eq, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      Complex.add_re, Complex.add_re, Complex.add_re, ← hcross, hPw]
    ring
  have hnorm_expand : ∀ z : EuclideanSpace ℂ (Fin M),
      (star (z : Fin M → ℂ) ⬝ᵥ (A *ᵥ (z : Fin M → ℂ))).re - 2 * (inner ℂ (b k) z).re +
        rhoBar * (‖z - w_bs k‖ ^ 2 + ‖z - w_t k‖ ^ 2) =
      (star (z : Fin M → ℂ) ⬝ᵥ (P *ᵥ (z : Fin M → ℂ))).re -
        2 * (star (z : Fin M → ℂ) ⬝ᵥ (rhs : Fin M → ℂ)).re +
        rhoBar * (‖w_bs k‖ ^ 2 + ‖w_t k‖ ^ 2) := by
    intro z
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    have hPz : (star (z : Fin M → ℂ) ⬝ᵥ (P *ᵥ (z : Fin M → ℂ))).re =
        (star (z : Fin M → ℂ) ⬝ᵥ (A *ᵥ (z : Fin M → ℂ))).re + 2 * rhoBar * ‖z‖ ^ 2 := by
      simp only [P, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hstar_z : (star (z : Fin M → ℂ) ⬝ᵥ (z : Fin M → ℂ)).re = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hstar_z]
    have hrhs_z : (star (z : Fin M → ℂ) ⬝ᵥ (rhs : Fin M → ℂ)).re =
        rhoBar * ((inner ℂ (w_bs k) z).re + (inner ℂ (w_t k) z).re) + (inner ℂ (b k) z).re := by
      have hdot_inner : ∀ u : EuclideanSpace ℂ (Fin M),
          star (z : Fin M → ℂ) ⬝ᵥ (u : Fin M → ℂ) = star (inner ℂ u z) := by
        intro u
        simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
          starRingEnd_apply, star_sum, star_mul, star_star]
        refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      rw [hdot_inner rhs, Complex.star_def, Complex.conj_re]
      dsimp [rhs]
      rw [inner_add_left]
      have hsm : inner ℂ (((rhoBar : ℝ) : ℂ) • (w_bs k + w_t k)) z =
          ((rhoBar : ℝ) : ℂ) * (inner ℂ (w_bs k) z + inner ℂ (w_t k) z) := by
        rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
          inner_add_left]
      change (inner ℂ (((rhoBar : ℝ) : ℂ) • (w_bs k + w_t k)) z + inner ℂ (b k) z).re =
        rhoBar * ((inner ℂ (w_bs k) z).re + (inner ℂ (w_t k) z).re) + (inner ℂ (b k) z).re
      rw [hsm]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
    have hcomm_bs : (inner ℂ z (w_bs k)).re = (inner ℂ (w_bs k) z).re := by
      rw [← Complex.conj_re (inner ℂ z (w_bs k)), inner_conj_symm]
    have hcomm_t : (inner ℂ z (w_t k)).re = (inner ℂ (w_t k) z).re := by
      rw [← Complex.conj_re (inner ℂ z (w_t k)), inner_conj_symm]
    rw [hPz, hrhs_z, hcomm_bs, hcomm_t]
    ring
  rw [hnorm_expand wStar, hnorm_expand (w k), hP_quad]
  have hd_rhs : (star (w k : Fin M → ℂ) ⬝ᵥ (rhs : Fin M → ℂ)).re =
      (star (wStar : Fin M → ℂ) ⬝ᵥ (rhs : Fin M → ℂ)).re + (star d ⬝ᵥ (rhs : Fin M → ℂ)).re := by
    have hw_eq : (w k : Fin M → ℂ) = (wStar : Fin M → ℂ) + d := by dsimp [d]; abel
    rw [hw_eq, star_add, add_dotProduct, Complex.add_re]
  rw [hd_rhs]
  linarith

/-- One iteration of Algorithm 1 (extrapolated PDA step, `CL2024_FA.tex:275-277`). -/
@[expose] noncomputable def pdaStep {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → EuclideanSpace ℂ (Fin M)) (lam theta P_max P_t rhoBar : ℝ)
    (t : Fin M → ℝ) (i : ℕ) (wPrev wCurr : Fin K → EuclideanSpace ℂ (Fin M)) :
    Fin K → EuclideanSpace ℂ (Fin M) :=
  let beta := (((i : ℝ) - 1) / ((i : ℝ) + 2) : ℝ)
  let z : Fin K → EuclideanSpace ℂ (Fin M) :=
    fun k ↦ wCurr k + ((beta : ℝ) : ℂ) • (wCurr k - wPrev k)
  let wBs := projBsPower P_max z
  let wT := projProbingRankOne (steeringVec lam theta t) P_t z
  pdaClosedFormUpdate A b wBs wT rhoBar

/-- Definitional equation for `pdaStep`. -/
theorem pdaStep_def {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → EuclideanSpace ℂ (Fin M)) (lam theta P_max P_t rhoBar : ℝ)
    (t : Fin M → ℝ) (i : ℕ) (wPrev wCurr : Fin K → EuclideanSpace ℂ (Fin M)) :
    pdaStep A b lam theta P_max P_t rhoBar t i wPrev wCurr =
      let beta := (((i : ℝ) - 1) / ((i : ℝ) + 2) : ℝ)
      let z : Fin K → EuclideanSpace ℂ (Fin M) :=
        fun k ↦ wCurr k + ((beta : ℝ) : ℂ) • (wCurr k - wPrev k)
      pdaClosedFormUpdate A b (projBsPower P_max z)
        (projProbingRankOne (steeringVec lam theta t) P_t z) rhoBar := rfl

/-! ### WMMSE quadratic-form equivalence, PDA distance majorization, and BSUM block descent -/

/-- WMMSE quadratic coefficient matrix
$\mathbf{A}_0(\mathbf{t}) = \sum_{j=1}^K \rho_j |u_j|^2 \mathbf{h}_j \mathbf{h}_j^{\mathrm{H}}$
(corrected from the printed scalar-noise expression in `CL2024_FA.tex:184`). -/
@[expose] noncomputable def wmmseMatrixA {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ j : Fin K, ((rho j * Complex.normSq (u j) : ℝ) : ℂ) •
    (Matrix.of fun m n ↦ h j m * star (h j n))

/-- Definitional equation for `wmmseMatrixA`. -/
theorem wmmseMatrixA_def {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    wmmseMatrixA h u rho =
      ∑ j : Fin K, ((rho j * Complex.normSq (u j) : ℝ) : ℂ) •
        (Matrix.of fun m n ↦ h j m * star (h j n)) := rfl

/-- WMMSE linear coefficient vector $\mathbf{b}_k(\mathbf{t}) = \rho_k u_k \mathbf{h}_k(\mathbf{t})$
(`CL2024_FA.tex:184`). -/
@[expose] noncomputable def wmmseVecB {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  ((rho k : ℝ) : ℂ) • (u k • h k)

/-- Definitional equation for `wmmseVecB`. -/
theorem wmmseVecB_def {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (k : Fin K) :
    wmmseVecB h u rho k = ((rho k : ℝ) : ℂ) • (u k • h k) := rfl

/-- For $\boldsymbol{\rho} \ge 0$, $\mathbf{A}_0(\mathbf{t})$ is Hermitian. -/
theorem wmmseMatrixA_isHermitian {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    (wmmseMatrixA h u rho).IsHermitian := by
  ext m n
  simp only [wmmseMatrixA, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- For $\boldsymbol{\rho} \ge 0$, $\mathbf{A}_0(\mathbf{t})$ is positive semidefinite. -/
theorem wmmseMatrixA_posSemidef {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) {rho : Fin K → ℝ} (hrho : ∀ j, 0 ≤ rho j) (x : Fin M → ℂ) :
    0 ≤ (star x ⬝ᵥ (wmmseMatrixA h u rho *ᵥ x)).re := by
  have hsum : star x ⬝ᵥ (wmmseMatrixA h u rho *ᵥ x) =
      ∑ j : Fin K, ((rho j * Complex.normSq (u j) : ℝ) : ℂ) *
        ((∑ m : Fin M, star (x m) * h j m) * star (∑ n : Fin M, star (x n) * h j n)) := by
    simp only [wmmseMatrixA, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, Pi.star_apply, smul_eq_mul, star_sum, star_mul, star_star,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext m
      rw [Finset.sum_comm]
    conv_rhs =>
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hmul :
      (∑ m : Fin M, star (x m) * h j m) * star (∑ n : Fin M, star (x n) * h j n) =
        ((Complex.normSq (∑ m : Fin M, star (x m) * h j m) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (hrho j) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

/-- Exact quadratic-form identity connecting `wmmseObj` to `wmmseMatrixA` and `wmmseVecB`:
$$\mathcal{F}(\mathbf{w}, \mathbf{t}, \mathbf{u}, \boldsymbol{\rho}) =
\sum_{k=1}^K \left[ \mathbf{w}_k^{\mathrm{H}} \mathbf{A}_0(\mathbf{t}) \mathbf{w}_k -
2\mathscr{R}\{\mathbf{b}_k(\mathbf{t})^{\mathrm{H}} \mathbf{w}_k\} +
\rho_k(1 + |u_k|^2\sigma_k^2) - \log \rho_k \right].$$ -/
theorem wmmseObj_eq_quadForm {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    wmmseObj h sigmaSq w u rho =
      ∑ k : Fin K,
        ((star (w k : Fin M → ℂ) ⬝ᵥ (wmmseMatrixA h u rho *ᵥ (w k : Fin M → ℂ))).re -
          2 * (inner ℂ (wmmseVecB h u rho k) (w k)).re +
          rho k * (1 + Complex.normSq (u k) * sigmaSq k) - Real.log (rho k)) := by
  have hquad_sum :
      ∑ k : Fin K,
        (star (w k : Fin M → ℂ) ⬝ᵥ (wmmseMatrixA h u rho *ᵥ (w k : Fin M → ℂ))).re =
      ∑ k : Fin K, rho k * Complex.normSq (u k) *
        ∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2 := by
    have hterm : ∀ k : Fin K,
        (star (w k : Fin M → ℂ) ⬝ᵥ (wmmseMatrixA h u rho *ᵥ (w k : Fin M → ℂ))).re =
        ∑ j : Fin K, rho j * Complex.normSq (u j) * ‖inner ℂ (h j) (w k)‖ ^ 2 := by
      intro k
      have hc : star (w k : Fin M → ℂ) ⬝ᵥ (wmmseMatrixA h u rho *ᵥ (w k : Fin M → ℂ)) =
          ∑ j : Fin K, ((rho j * Complex.normSq (u j) : ℝ) : ℂ) *
            ((inner ℂ (h j) (w k)) * star (inner ℂ (h j) (w k))) := by
        simp only [wmmseMatrixA, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.of_apply, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
          starRingEnd_apply, smul_eq_mul, star_sum, star_mul, star_star,
          Finset.sum_mul, Finset.mul_sum]
        conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext m
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hc, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (inner ℂ (h j) (w k)) * star (inner ℂ (h j) (w k)) =
          ((‖inner ℂ (h j) (w k)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
  have hmse_expand : ∀ k : Fin K,
      rho k * (‖1 - (starRingEnd ℂ) (u k) * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖(starRingEnd ℂ) (u k) * inner ℂ (h k) (w i)‖ ^ 2) +
        Complex.normSq (u k) * sigmaSq k) - Real.log (rho k) =
      rho k * Complex.normSq (u k) * (∑ i : Fin K, ‖inner ℂ (h k) (w i)‖ ^ 2) -
        2 * (inner ℂ (wmmseVecB h u rho k) (w k)).re +
        rho k * (1 + Complex.normSq (u k) * sigmaSq k) - Real.log (rho k) := by
    intro k
    have h1 : ‖1 - star (u k) * inner ℂ (h k) (w k)‖ ^ 2 =
        1 - 2 * (star (u k) * inner ℂ (h k) (w k)).re +
          Complex.normSq (u k) * ‖inner ℂ (h k) (w k)‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
        Complex.normSq_mul, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.star_def, Complex.normSq_conj]
      ring
    have h2 : ∑ i ∈ Finset.univ.erase k, ‖star (u k) * inner ℂ (h k) (w i)‖ ^ 2 =
        Complex.normSq (u k) * ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (h k) (w i)‖ ^ 2 := by
      simp_rw [norm_mul, mul_pow, norm_star, ← Complex.normSq_eq_norm_sq, ← Finset.mul_sum]
    have hb_re : (inner ℂ (wmmseVecB h u rho k) (w k)).re =
        rho k * (star (u k) * inner ℂ (h k) (w k)).re := by
      change (inner ℂ (((rho k : ℝ) : ℂ) • (u k • h k)) (w k)).re =
        rho k * (star (u k) * inner ℂ (h k) (w k)).re
      rw [inner_smul_left, inner_smul_left, starRingEnd_apply, Complex.star_def,
        Complex.conj_ofReal, Complex.re_ofReal_mul]
    change rho k * (‖1 - star (u k) * inner ℂ (h k) (w k)‖ ^ 2 +
        (∑ i ∈ Finset.univ.erase k, ‖star (u k) * inner ℂ (h k) (w i)‖ ^ 2) +
        Complex.normSq (u k) * sigmaSq k) - Real.log (rho k) = _
    rw [h1, h2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hb_re]
    ring
  dsimp [wmmseObj]
  simp_rw [hmse_expand]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← hquad_sum]

/-- PDA quadratic penalty objective (`CL2024_FA.tex:214`, `op:pri_proj`):
$\mathcal{F}(\mathbf{w}, \mathbf{t}, \mathbf{u}, \boldsymbol{\rho}) +
\bar{\rho}\,\mathrm{dist}^2(\mathbf{w}, \mathcal{C}_{\mathsf{BS}}) +
\bar{\rho}\,\mathrm{dist}^2(\mathbf{w}, \mathcal{C}_t)$,
written explicitly via the exact projections $\Pi_{\mathcal{C}_{\mathsf{BS}}}(\mathbf{w})$ and
$\Pi_{\mathcal{C}_t}(\mathbf{w})$. -/
@[expose] noncomputable def pdaPenalizedObj {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max P_t rhoBar : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) : ℝ :=
  wmmseObj h sigmaSq w u rho +
    rhoBar *
      ((∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2) +
        (∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t w k‖ ^ 2))

/-- Definitional equation for `pdaPenalizedObj`. -/
theorem pdaPenalizedObj_def {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max P_t rhoBar : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t w u rho =
      wmmseObj h sigmaSq w u rho +
        rhoBar *
          ((∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2) +
            (∑ k : Fin K,
              ‖w k - projProbingRankOne (steeringVec lam theta t) P_t w k‖ ^ 2)) := rfl

/-- Distance-majorized PDA upper bound at anchor $\tilde{\mathbf{w}}$ (`CL2024_FA.tex:260`,
`op:pda`):
$\mathcal{F}(\mathbf{w}, \mathbf{t}, \mathbf{u}, \boldsymbol{\rho}) +
\bar{\rho}\left(\|\mathbf{w} - \Pi_{\mathcal{C}_{\mathsf{BS}}}(\tilde{\mathbf{w}})\|_2^2 +
\|\mathbf{w} - \Pi_{\mathcal{C}_t}(\tilde{\mathbf{w}})\|_2^2\right)$. -/
@[expose] noncomputable def pdaSurrogateUpperBound {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max P_t rhoBar : ℝ) (t : Fin M → ℝ)
    (wTilde w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) : ℝ :=
  wmmseObj h sigmaSq w u rho +
    rhoBar *
      ((∑ k : Fin K, ‖w k - projBsPower P_max wTilde k‖ ^ 2) +
        (∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t wTilde k‖ ^ 2))

/-- Definitional equation for `pdaSurrogateUpperBound`. -/
theorem pdaSurrogateUpperBound_def {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max P_t rhoBar : ℝ) (t : Fin M → ℝ)
    (wTilde w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t wTilde w u rho =
      wmmseObj h sigmaSq w u rho +
        rhoBar *
          ((∑ k : Fin K, ‖w k - projBsPower P_max wTilde k‖ ^ 2) +
            (∑ k : Fin K,
              ‖w k - projProbingRankOne (steeringVec lam theta t) P_t wTilde k‖ ^ 2)) := rfl

/-- Tightness of the PDA distance-majorized surrogate at $\mathbf{w} = \tilde{\mathbf{w}}$. -/
theorem pdaSurrogateUpperBound_self_eq {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max P_t rhoBar : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t w w u rho =
      pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t w u rho := rfl

/-- Global majorization (`CL2024_FA.tex:223-226`, `eq:dis_maj_w`): for $\bar{\rho} \ge 0$,
$P_{\max} \ge 0$, $P_t > 0$, $1 \le M$, and $S(\tilde{\mathbf{w}}), S(\mathbf{w}) > 0$,
`pdaSurrogateUpperBound` globally upper-bounds `pdaPenalizedObj` at every $\mathbf{w}$. -/
theorem pdaPenalizedObj_le_pdaSurrogateUpperBound {M K : ℕ} (hM : 1 ≤ M)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta : ℝ) {P_max P_t rhoBar : ℝ} (hPmax : 0 ≤ P_max) (hPt : 0 < P_t)
    (hrhoBar : 0 ≤ rhoBar) (t : Fin M → ℝ)
    {wTilde w : Fin K → EuclideanSpace ℂ (Fin M)}
    (hSwT_pos : 0 < probingEnergy (steeringVec lam theta t) wTilde)
    (hSw_pos : 0 < probingEnergy (steeringVec lam theta t) w)
    (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t w u rho ≤
      pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t wTilde w u rho := by
  dsimp [pdaPenalizedObj, pdaSurrogateUpperBound]
  have ha_ne : steeringVec lam theta t ≠ 0 := steeringVec_ne_zero hM lam theta t
  have hbs_mem : projBsPower P_max wTilde ∈ bsPowerSet P_max := projBsPower_mem hPmax wTilde
  have h1 : ∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2 ≤
      ∑ k : Fin K, ‖w k - projBsPower P_max wTilde k‖ ^ 2 :=
    projBsPower_isBestApprox hPmax w hbs_mem
  have ht_mem : P_t ≤ probingEnergy (steeringVec lam theta t)
      (projProbingRankOne (steeringVec lam theta t) P_t wTilde) := by
    by_cases hfe : P_t ≤ probingEnergy (steeringVec lam theta t) wTilde
    · dsimp [projProbingRankOne]
      rw [ite_eq_left hfe]
      exact hfe
    · push Not at hfe
      exact (projProbingRankOne_kkt ha_ne hPt hSwT_pos hfe).2.1.symm.le
  have h2 :
      ∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t w k‖ ^ 2 ≤
        ∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t wTilde k‖ ^ 2 :=
    projProbingRankOne_isBestApprox ha_ne hPt hSw_pos ht_mem
  have hsum_le :
      (∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2) +
        (∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t w k‖ ^ 2) ≤
      (∑ k : Fin K, ‖w k - projBsPower P_max wTilde k‖ ^ 2) +
        (∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t wTilde k‖ ^ 2) :=
    add_le_add h1 h2
  nlinarith

/-- Exact identity relating `pdaSurrogateUpperBound` to `pdaSurrogateObj` via
`wmmseObj_eq_quadForm`. -/
theorem pdaSurrogateUpperBound_eq_pdaSurrogateObj {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max P_t rhoBar : ℝ) (t : Fin M → ℝ)
    (wTilde w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t wTilde w u rho =
      pdaSurrogateObj (wmmseMatrixA h u rho) (wmmseVecB h u rho)
        (projBsPower P_max wTilde)
        (projProbingRankOne (steeringVec lam theta t) P_t wTilde) rhoBar w +
      ∑ k : Fin K, (rho k * (1 + Complex.normSq (u k) * sigmaSq k) - Real.log (rho k)) := by
  dsimp [pdaSurrogateUpperBound, pdaSurrogateObj]
  rw [wmmseObj_eq_quadForm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Monotone descent of the PDA penalty objective under the unextrapolated closed-form PDA
update $\mathbf{w}^{\mathrm{next}} = \mathrm{pdaClosedFormUpdate}(\mathbf{A}_0, \mathbf{b},
\Pi_{\mathcal{C}_{\mathsf{BS}}}(\tilde{\mathbf{w}}), \Pi_{\mathcal{C}_t}(\tilde{\mathbf{w}}),
\bar{\rho})$, and combined 3-block BSUM descent across $(\mathbf{u}, \boldsymbol{\rho},
\mathbf{w})$ (`CL2024_FA.tex:186-191`, `214-268`). -/
theorem pda_bsum_block_descent {M K : ℕ} (hM : 1 ≤ M)
    (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (lam theta : ℝ) {P_max P_t rhoBar : ℝ} (hPmax : 0 ≤ P_max) (hPt : 0 < P_t)
    (hrhoBar : 0 < rhoBar) (t : Fin M → ℝ)
    (wPrev : Fin K → EuclideanSpace ℂ (Fin M)) (uPrev : Fin K → ℂ)
    {rhoPrev : Fin K → ℝ} (hrhoPrev : ∀ k, 0 < rhoPrev k)
    (hSwPrev_pos : 0 < probingEnergy (steeringVec lam theta t) wPrev) :
    let uNext := wmmseOptU h sigmaSq wPrev
    let rhoNext := wmmseOptRho h sigmaSq wPrev
    let wNext := pdaClosedFormUpdate (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
      (projBsPower P_max wPrev) (projProbingRankOne (steeringVec lam theta t) P_t wPrev) rhoBar
    0 < probingEnergy (steeringVec lam theta t) wNext →
      pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext uNext rhoNext ≤
        pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uPrev rhoPrev := by
  intro uNext rhoNext wNext hSwNext_pos
  have hrhoNext_pos : ∀ k, 0 < rhoNext k := fun k ↦
    (wmmseOptRho_eq_one_add_sinr h hsigma wPrev k).2.1
  have hu_step :
      pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoPrev ≤
        pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uPrev rhoPrev := by
    dsimp [pdaPenalizedObj]
    linarith [wmmseObj_le_of_wmmseOptU h hsigma wPrev uPrev (fun k ↦ le_of_lt (hrhoPrev k))]
  have hrho_step :
      pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext ≤
        pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoPrev := by
    dsimp [pdaPenalizedObj]
    linarith [wmmseObj_le_of_wmmseOptRho h hsigma wPrev hrhoPrev]
  have hw_step :
      pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext uNext rhoNext ≤
        pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext := by
    calc pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext uNext rhoNext
        ≤ pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t wPrev wNext uNext rhoNext :=
          pdaPenalizedObj_le_pdaSurrogateUpperBound hM h sigmaSq lam theta hPmax hPt
            (le_of_lt hrhoBar) t hSwPrev_pos hSwNext_pos uNext rhoNext
      _ = pdaSurrogateObj (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
            (projBsPower P_max wPrev)
            (projProbingRankOne (steeringVec lam theta t) P_t wPrev) rhoBar wNext +
          ∑ k : Fin K, (rhoNext k * (1 + Complex.normSq (uNext k) * sigmaSq k) -
            Real.log (rhoNext k)) :=
          pdaSurrogateUpperBound_eq_pdaSurrogateObj h sigmaSq lam theta P_max P_t rhoBar t
            wPrev wNext uNext rhoNext
      _ ≤ pdaSurrogateObj (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
            (projBsPower P_max wPrev)
            (projProbingRankOne (steeringVec lam theta t) P_t wPrev) rhoBar wPrev +
          ∑ k : Fin K, (rhoNext k * (1 + Complex.normSq (uNext k) * sigmaSq k) -
            Real.log (rhoNext k)) := by
          linarith [pdaClosedFormUpdate_isGlobalMin
            (wmmseMatrixA_isHermitian h uNext rhoNext)
            (wmmseMatrixA_posSemidef h uNext (fun k ↦ le_of_lt (hrhoNext_pos k)))
            (wmmseVecB h uNext rhoNext) (projBsPower P_max wPrev)
            (projProbingRankOne (steeringVec lam theta t) P_t wPrev) hrhoBar wPrev]
      _ = pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t wPrev wPrev uNext rhoNext :=
          (pdaSurrogateUpperBound_eq_pdaSurrogateObj h sigmaSq lam theta P_max P_t rhoBar t
            wPrev wPrev uNext rhoNext).symm
      _ = pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext :=
          pdaSurrogateUpperBound_self_eq h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext
  linarith

end Papers.arxiv_2405_06516
