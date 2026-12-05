module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Solvability
   of a class of systems of quadratic integral equations", arXiv:2403.07119,
   https://arxiv.org/abs/2403.07119v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_07119/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Papers.arxiv_2403_07119.Existence

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuity of the Solution with Respect to the Nonlinearity (Theorem 1.4) and Instantiation

This module formalizes Section 3 and Theorem 1.4 of Yuming Chen and Vitali Vougalter,
*"Solvability of a class of systems of quadratic integral equations"* (`arXiv:2403.07119v1`),
under standard Lean axioms, together with a concrete non-degenerate $N = 2$ intended-domain
instantiation verifying that all hypotheses of Theorems 1.3 and 1.4 are jointly satisfied:
1. Perturbation estimates (\ref{up1up2})–(\ref{p1p2}) bounding
   $\|u_{p,1} - u_{p,2}\|_{H^1(\mathbb{R}, \mathbb{R}^N)}$ in terms of
   $\|g_1 - g_2\|_{C^1(I, \mathbb{R}^N)}$.
2. Theorem 1.4 (`theorem_1_4`, and `theorem_1_4_sqrt_two` for $c_a = \sqrt{2}$): Lipschitz
   dependence (\ref{cont}) of the resulting solution $u_j = u_0 + u_{p,j}$ of system (\ref{p})
   with respect to $g_j \in D_M$:
   \[
     \|u_1 - u_2\|_{H^1(\mathbb{R}, \mathbb{R}^N)}
     \le \frac{\sigma}{2 M (1 - \sigma)}
       \bigl(\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1\bigr)
       \|g_1 - g_2\|_{C^1(I, \mathbb{R}^N)}.
   \]
3. Concrete non-degenerate $N = 2$ system (`witness_satisfies_theorem_1_3_and_1_4`) with
   nontrivial $W^{1,\infty}(\mathbb{R})$ potentials, nontrivial $W^{1,1}(\mathbb{R})$ kernels,
   nontrivial $H^1(\mathbb{R}, \mathbb{R}^2)$ base profile, and two distinct nonlinearities
   $g_1 \ne g_2$ satisfying all hypotheses of Theorems 1.3 and 1.4 simultaneously.

## Main declarations

- `Papers.arxiv_2403_07119.norm_compLp2_diff_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_diff_apply_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_diff_le`: difference estimates
  (\ref{g12u0up2mn})–(\ref{rup2h1r}) for $\tau_{g_1} v - \tau_{g_2} v$.
- `Papers.arxiv_2403_07119.one_sub_sigmaConst_mul_norm_sub_le`,
  `Papers.arxiv_2403_07119.norm_perturbedFixedPoint_sub_le`: fixed-point stability estimates
  (\ref{sigma}) and (\ref{p1p2}).
- `Papers.arxiv_2403_07119.theorem_1_4`,
  `Papers.arxiv_2403_07119.theorem_1_4_sqrt_two`: Theorem 1.4 (\ref{cont}).
- `Papers.arxiv_2403_07119.witnessLorentzKernel`,
  `Papers.arxiv_2403_07119.witnessLorentzPotential`,
  `Papers.arxiv_2403_07119.witnessKernel`,
  `Papers.arxiv_2403_07119.witnessOp`,
  `Papers.arxiv_2403_07119.witnessBase`,
  `Papers.arxiv_2403_07119.witnessG₁`,
  `Papers.arxiv_2403_07119.witnessG₂`,
  `Papers.arxiv_2403_07119.witness_satisfies_theorem_1_3_and_1_4`: concrete non-degenerate
  $N = 2$ instantiation of all hypotheses of Theorems 1.3 and 1.4.

## Source correspondence

Corresponds to Theorem 1.4 and Section 3 of `main.tex`
(`arXiv:2403.07119v1`):
- Theorem 1.4, `\label{cont}` (lines 352–369, 784–785):
  `Papers.arxiv_2403_07119.theorem_1_4`,
  `Papers.arxiv_2403_07119.theorem_1_4_sqrt_two`.
- `\label{up1up2}`–`\label{sigma}` (lines 651–683):
  `Papers.arxiv_2403_07119.one_sub_sigmaConst_mul_norm_sub_le`.
- `\label{12}`–`\label{rup2h1r}` (lines 690–772):
  `Papers.arxiv_2403_07119.norm_compLp2_diff_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_diff_apply_le`,
  `Papers.arxiv_2403_07119.norm_tauOp_diff_le`.
- `\label{p1p2}` (lines 779–782):
  `Papers.arxiv_2403_07119.norm_perturbedFixedPoint_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval NNReal

namespace Papers.arxiv_2403_07119

open TauCeti TauCeti.W1p

local instance instFactOneLeNNRealTwoContinuity : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeENNRealTwoContinuity : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Operator difference estimates in $g$ (\ref{12})–(\ref{rup2h1r}) -/

section OperatorDifference

variable {N : ℕ}

/-- $L^2(\mathbb{R})$ norm bound (\ref{g12u0up2mn}) for
$y \mapsto [g_{1,m} - g_{2,m}](u_0(y) + v(y))$:
$\|g_{1,m}(u_0 + v) - g_{2,m}(u_0 + v)\|_{L^2(\mathbb{R})} \le
\|g_1 - g_2\|_{C^1(I, \mathbb{R}^N)} (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)$. -/
theorem norm_compLp2_diff_le (u₀ v : H1Vec N) {ρ M : ℝ}
    (hv : v ∈ h1VecClosedBall N ρ) (hρ : ρ ≤ 1)
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}
    (hg₁ : Assumption1_2 N u₀ M g₁) (hg₂ : Assumption1_2 N u₀ M g₂)
    (m : Fin N) :
    ‖compLp2 u₀ v hv hρ hg₁ m - compLp2 u₀ v hv hρ hg₂ m‖ ≤
      c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) * (‖u₀‖ + 1) := by
  set L : ℝ := c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂)
  have hL_nn : 0 ≤ L := c1VecNormOn_nonneg _ _
  have hv_le : ‖v‖ ≤ 1 := (mem_h1VecClosedBall_iff.mp hv).trans hρ
  have hmem := (memLp_comp_h1VecEval_add u₀ v hv hρ hg₁ m).sub
    (memLp_comp_h1VecEval_add u₀ v hv hρ hg₂ m)
  have hdiff_ae : (⇑(compLp2 u₀ v hv hρ hg₁ m - compLp2 u₀ v hv hρ hg₂ m)) =ᵐ[volume]
      fun y : ℝ ↦ g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m := by
    filter_upwards [Lp.coeFn_sub (compLp2 u₀ v hv hρ hg₁ m) (compLp2 u₀ v hv hρ hg₂ m),
      compLp2_ae_eq u₀ v hv hρ hg₁ m, compLp2_ae_eq u₀ v hv hρ hg₂ m] with y hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hsq : ‖compLp2 u₀ v hv hρ hg₁ m - compLp2 u₀ v hv hρ hg₂ m‖ ^ 2 ≤
      (L * (‖u₀‖ + 1)) ^ 2 := by
    have hnorm_sq : ‖compLp2 u₀ v hv hρ hg₁ m - compLp2 u₀ v hv hρ hg₂ m‖ ^ 2 =
        ∫ y : ℝ, |g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m| ^ 2 := by
      have hcongr : (compLp2 u₀ v hv hρ hg₁ m - compLp2 u₀ v hv hρ hg₂ m) =
          hmem.toLp _ := by
        refine Lp.ext ?_
        filter_upwards [hdiff_ae, hmem.coeFn_toLp] with y hy1 hy2
        exact hy1.trans hy2.symm
      rw [hcongr, MemLp.norm_toLp_sq]
      simp [Real.norm_eq_abs]
    rw [hnorm_sq]
    have hpt : ∀ y : ℝ, |g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m| ^ 2 ≤
        L ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2 := by
      intro y
      have hsub_pt := abs_sub_apply_le_c1VecNormOn_sub_mul_norm (baseEuclidBallRadius_pos u₀)
        (mem_c1VecClosedBall_iff.mp hg₁.mem_ball).1
        (mem_c1VecClosedBall_iff.mp hg₂.mem_ball).1 (hg₁.map_zero m) (hg₂.map_zero m)
        (h1VecEval_add_mem_baseEuclidBall u₀ v hv hρ y)
      have hsq' : |g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m| ^ 2 ≤
          (L * ‖h1VecEval (u₀ + v) y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsub_pt 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2] at hsq'
      simpa only [Real.norm_eq_abs, h1VecEval_apply] using hsq'
    have hcomp_int : Integrable
        (fun y : ℝ ↦ |g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m| ^ 2) volume := by
      simpa [Real.norm_eq_abs] using
        hmem.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have hk_int : ∀ k : Fin N,
        Integrable (fun y : ℝ ↦ |realLineEval ((u₀ + v) k) y| ^ 2) volume := by
      intro k
      have hmem_val : MemLp (W1p.value ((u₀ + v) k) : ℝ → ℝ) 2 volume :=
        (Lp.memLp _).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
      have hae_sq : (fun y : ℝ ↦ ‖W1p.value ((u₀ + v) k) y‖ ^ 2) =ᵐ[volume]
          fun y : ℝ ↦ |realLineEval ((u₀ + v) k) y| ^ 2 := by
        filter_upwards [value_ae_eq_realLineEval ((u₀ + v) k)] with y hy
        rw [hy, Real.norm_eq_abs]
      exact (hmem_val.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr
        (by simpa using hae_sq)
    have hsum_int : Integrable
        (fun y : ℝ ↦ L ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2) volume :=
      Integrable.const_mul (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hk_int k) (L ^ 2)
    have hint_le : (∫ y : ℝ,
          |g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m| ^ 2) ≤
        L ^ 2 * ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := by
      calc ∫ y : ℝ, |g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m| ^ 2
          ≤ ∫ y : ℝ, L ^ 2 * ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2 :=
              integral_mono hcomp_int hsum_int hpt
        _ = L ^ 2 * ∫ y : ℝ, ∑ k : Fin N, |realLineEval ((u₀ + v) k) y| ^ 2 :=
              MeasureTheory.integral_const_mul _ _
        _ = L ^ 2 * ∑ k : Fin N, ∫ y : ℝ, |realLineEval ((u₀ + v) k) y| ^ 2 := by
              rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hk_int k]
        _ = L ^ 2 * ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hval_sq := W1p.integral_value_sq_eq_norm_value_sq ((u₀ + v) k)
              have htop : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
                rw [Opens.coe_top, Measure.restrict_univ]
              have hval_sq' : ∫ x : ℝ, (W1p.value ((u₀ + v) k) : ℝ → ℝ) x ^ 2 =
                  ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := by
                rw [← norm_h1ValueL ((u₀ + v) k)] at hval_sq
                simpa [htop] using hval_sq
              rw [← hval_sq']
              refine integral_congr_ae ?_
              filter_upwards [value_ae_eq_realLineEval ((u₀ + v) k)] with y hy
              rw [hy, sq_abs]
    have hnorm_sum : ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 ≤ (‖u₀‖ + 1) ^ 2 := by
      have h1 : ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 ≤ ‖u₀ + v‖ ^ 2 := by
        rw [norm_h1Vec_sq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 : ‖u₀ + v‖ ≤ ‖u₀‖ + 1 :=
        (norm_add_le u₀ v).trans (add_le_add_right hv_le ‖u₀‖)
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    calc ∫ y : ℝ, |g₁ (h1VecEval (u₀ + v) y) m - g₂ (h1VecEval (u₀ + v) y) m| ^ 2
        ≤ L ^ 2 * ∑ k : Fin N, ‖h1ValueL ((u₀ + v) k)‖ ^ 2 := hint_le
      _ ≤ L ^ 2 * (‖u₀‖ + 1) ^ 2 := mul_le_mul_of_nonneg_left hnorm_sum (sq_nonneg L)
      _ = (L * (‖u₀‖ + 1)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ L * (‖u₀‖ + 1) := mul_nonneg hL_nn (by positivity)
  nlinarith [norm_nonneg (compLp2 u₀ v hv hρ hg₁ m - compLp2 u₀ v hv hρ hg₂ m), hrhs_nn]

private lemma mulL_sub_right_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hbil : E →L[ℝ] E →L[ℝ] E) (A B₁ B₂ : E) :
    hbil A B₁ - hbil A B₂ = hbil A (B₁ - B₂) :=
  (map_sub (hbil A) B₁ B₂).symm

/-- Componentwise difference bound (\ref{rup2})–(\ref{kg1g2u0up2nh}) for
$(\tau_{g_1} v)_m - (\tau_{g_2} v)_m$ when $v \in B_\rho$. -/
theorem norm_tauOp_diff_apply_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg₁ : Assumption1_2 N u₀ M g₁) (hg₂ : Assumption1_2 N u₀ M g₂)
    {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ) (m : Fin N) :
    ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ v m - tauOp N K u₀ T g₂ ρ M hρ hg₂ v m‖ ≤
      c_a * ‖T m‖ * w1SumNorm (K m) * (‖u₀‖ + 1) ^ 2 *
        c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) := by
  have hc := hc_a.pos.le
  have hL := c1VecNormOn_nonneg (baseEuclidBall u₀) (g₁ - g₂)
  let A : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := T m (u₀ m + v m)
  let B₁ : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) :=
    w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg₁ m)
  let B₂ : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) :=
    w11ConvH1L (K m) (compLp2 u₀ v hv hρ hg₂ m)
  let D : Lp ℝ 2 (volume : Measure ℝ) := compLp2 u₀ v hv hρ hg₁ m - compLp2 u₀ v hv hρ hg₂ m
  let hbil := W1p.mulL (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) (by simp)
  have hsplit : (tauOp N K u₀ T g₁ ρ M hρ hg₁ v m - tauOp N K u₀ T g₂ ρ M hρ hg₂ v m :
        W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞)) =
      hbil A (w11ConvH1L (K m) D) := by
    have ht1 : (tauOp N K u₀ T g₁ ρ M hρ hg₁ v m :
          W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞)) = hbil A B₁ :=
      tauOp_apply_of_mem hρ hg₁ hv m
    have ht2 : (tauOp N K u₀ T g₂ ρ M hρ hg₂ v m :
          W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞)) = hbil A B₂ :=
      tauOp_apply_of_mem hρ hg₂ hv m
    have hD : (w11ConvH1L (K m) D : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞)) = B₁ - B₂ :=
      map_sub (w11ConvH1L (K m)) _ _
    rw [ht1, ht2, hD]
    exact mulL_sub_right_cont hbil A B₁ B₂
  have hA : ‖A‖ ≤ ‖T m‖ * (‖u₀‖ + 1) := norm_op_add_le (T m) u₀ v hv hρ m
  have hKD : ‖w11ConvH1L (K m) D‖ ≤
      w1SumNorm (K m) * (c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) * (‖u₀‖ + 1)) := by
    have hconv := norm_w11ConvH1L_le (K m) D
    have hcomp := norm_compLp2_diff_le u₀ v hv hρ hg₁ hg₂ m
    exact hconv.trans (mul_le_mul_of_nonneg_left hcomp (w1SumNorm_nonneg (K m)))
  have hmul : ‖hbil A (w11ConvH1L (K m) D)‖ ≤ c_a * ‖A‖ * ‖w11ConvH1L (K m) D‖ := by
    have hmul_eq : hbil A (w11ConvH1L (K m) D) =
        W1p.mul (p := (2 : ℝ≥0)) (by simp) A (w11ConvH1L (K m) D) :=
      W1p.mulL_apply (p := (2 : ℝ≥0)) (by simp) A (w11ConvH1L (K m) D)
    rw [hmul_eq]
    exact hc_a.mul_le A (w11ConvH1L (K m) D)
  have hgoal_eq :
      ‖(tauOp N K u₀ T g₁ ρ M hρ hg₁ v m - tauOp N K u₀ T g₂ ρ M hρ hg₂ v m :
        W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))‖ =
      ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ v m - tauOp N K u₀ T g₂ ρ M hρ hg₂ v m‖ := rfl
  rw [← hgoal_eq, hsplit]
  refine hmul.trans ?_
  have hp : c_a * ‖A‖ * ‖w11ConvH1L (K m) D‖ ≤
      c_a * (‖T m‖ * (‖u₀‖ + 1)) *
        (w1SumNorm (K m) * (c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) * (‖u₀‖ + 1))) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hA hc) hKD (norm_nonneg _) ?_
    positivity
  exact hp.trans_eq (by ring)

/-- Vector $H^1(\mathbb{R}, \mathbb{R}^N)$ difference bound (\ref{rup2h1r}) for
$\tau_{g_1} v - \tau_{g_2} v$ when $v \in B_\rho$:
$\|\tau_{g_1} v - \tau_{g_2} v\|_{H^1(\mathbb{R}, \mathbb{R}^N)} \le
c_a Q (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)^2 \|g_1 - g_2\|_{C^1(I, \mathbb{R}^N)}$. -/
theorem norm_tauOp_diff_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg₁ : Assumption1_2 N u₀ M g₁) (hg₂ : Assumption1_2 N u₀ M g₂)
    {v : H1Vec N} (hv : v ∈ h1VecClosedBall N ρ) :
    ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ v - tauOp N K u₀ T g₂ ρ M hρ hg₂ v‖ ≤
      c_a * constQ N K T * (‖u₀‖ + 1) ^ 2 *
        c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) := by
  have hc := hc_a.pos.le
  have hL := c1VecNormOn_nonneg (baseEuclidBall u₀) (g₁ - g₂)
  set C : ℝ := c_a * (‖u₀‖ + 1) ^ 2 * c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsq : ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ v - tauOp N K u₀ T g₂ ρ M hρ hg₂ v‖ ^ 2 ≤
      (c_a * constQ N K T * (‖u₀‖ + 1) ^ 2 *
        c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, mul_pow, constQ_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hmul_sum :
        (c_a ^ 2 * ∑ m : Fin N, ‖T m‖ ^ 2 * w1SumNorm (K m) ^ 2) * (‖u₀‖ + 1) ^ 4 *
          c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) ^ 2 =
        ∑ m : Fin N, (C * (‖T m‖ * w1SumNorm (K m))) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [C]
      ring
    have hpow4 : ((‖u₀‖ + 1) ^ 2) ^ 2 = (‖u₀‖ + 1) ^ 4 := by ring
    rw [hpow4, hmul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    simp only [PiLp.sub_apply]
    have hm := norm_tauOp_diff_apply_le (K := K) (T := T) hc_a hρ hg₁ hg₂ hv m
    have hmsq : ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ v m - tauOp N K u₀ T g₂ ρ M hρ hg₂ v m‖ ^ 2 ≤
        (C * (‖T m‖ * w1SumNorm (K m))) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact hm.trans_eq (by dsimp [C]; ring)
    exact hmsq
  have hQ_nn : 0 ≤ constQ N K T := Real.sqrt_nonneg _
  have hrhs_nn : 0 ≤ c_a * constQ N K T * (‖u₀‖ + 1) ^ 2 *
      c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) := by positivity
  nlinarith [norm_nonneg (tauOp N K u₀ T g₁ ρ M hρ hg₁ v - tauOp N K u₀ T g₂ ρ M hρ hg₂ v)]

end OperatorDifference

/-! ### 2. Fixed-point stability and Theorem 1.4 (\ref{up1up2})–(\ref{cont}) -/

section MainTheorem1_4

variable {N : ℕ}

/-- Triangle-inequality bound (\ref{up1up2})–(\ref{sigma}): for fixed points $u_{p,1}, u_{p,2}
\in B_\rho$ of $\tau_{g_1}, \tau_{g_2}$,
$(1 - \sigma) \|u_{p,1} - u_{p,2}\|_{H^1(\mathbb{R}, \mathbb{R}^N)} \le
\|\tau_{g_1} u_{p,2} - \tau_{g_2} u_{p,2}\|_{H^1(\mathbb{R}, \mathbb{R}^N)}$. -/
theorem one_sub_sigmaConst_mul_norm_sub_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ} (hρ : ρ ≤ 1)
    (hg₁ : Assumption1_2 N u₀ M g₁) (hg₂ : Assumption1_2 N u₀ M g₂)
    {u_p1 u_p2 : H1Vec N}
    (hu_p1 : u_p1 ∈ h1VecClosedBall N ρ) (hu_p2 : u_p2 ∈ h1VecClosedBall N ρ)
    (hfix1 : tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p1 = u_p1)
    (hfix2 : tauOp N K u₀ T g₂ ρ M hρ hg₂ u_p2 = u_p2) :
    (1 - sigmaConst c_a N K u₀ T M) * ‖u_p1 - u_p2‖ ≤
      ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p2 - tauOp N K u₀ T g₂ ρ M hρ hg₂ u_p2‖ := by
  have hsplit : u_p1 - u_p2 =
      (tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p1 - tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p2) +
      (tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p2 - tauOp N K u₀ T g₂ ρ M hρ hg₂ u_p2) := by
    rw [hfix1, hfix2]
    abel
  have htri : ‖u_p1 - u_p2‖ ≤
      ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p1 - tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p2‖ +
      ‖tauOp N K u₀ T g₁ ρ M hρ hg₁ u_p2 - tauOp N K u₀ T g₂ ρ M hρ hg₂ u_p2‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have hcontr := norm_tauOp_sub_le (K := K) (T := T) hc_a hρ hg₁ hu_p1 hu_p2
  linarith

/-- Perturbed fixed-point continuity bound (\ref{p1p2}):
$\|u_{p,1} - u_{p,2}\|_{H^1(\mathbb{R}, \mathbb{R}^N)} \le
\frac{c_a}{1 - \sigma} (\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1)^2 Q
\|g_1 - g_2\|_{C^1(I, \mathbb{R}^N)}$. -/
theorem norm_perturbedFixedPoint_sub_le {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T)
    (hg₁ : Assumption1_2 N u₀ M g₁) (hg₂ : Assumption1_2 N u₀ M g₂)
    (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    ‖perturbedFixedPoint hc_a hρ_pos hρ h1 hg₁ hrub -
        perturbedFixedPoint hc_a hρ_pos hρ h1 hg₂ hrub‖ ≤
      (c_a / (1 - sigmaConst c_a N K u₀ T M)) * (‖u₀‖ + 1) ^ 2 * constQ N K T *
        c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) := by
  have hσ_lt : sigmaConst c_a N K u₀ T M < 1 := sigmaConst_lt_one hc_a h1 hg₁ hρ hrub
  have h1mσ_pos : 0 < 1 - sigmaConst c_a N K u₀ T M := sub_pos.mpr hσ_lt
  obtain ⟨hu_p1, hfix1, _, _⟩ := perturbedFixedPoint_spec hc_a hρ_pos hρ h1 hg₁ hrub
  obtain ⟨hu_p2, hfix2, _, _⟩ := perturbedFixedPoint_spec hc_a hρ_pos hρ h1 hg₂ hrub
  have hleft := one_sub_sigmaConst_mul_norm_sub_le (K := K) (T := T) hc_a hρ hg₁ hg₂
    hu_p1 hu_p2 hfix1 hfix2
  have hright := norm_tauOp_diff_le (K := K) (T := T) hc_a hρ hg₁ hg₂ hu_p2
  have hcomb : (1 - sigmaConst c_a N K u₀ T M) *
      ‖perturbedFixedPoint hc_a hρ_pos hρ h1 hg₁ hrub -
        perturbedFixedPoint hc_a hρ_pos hρ h1 hg₂ hrub‖ ≤
      c_a * constQ N K T * (‖u₀‖ + 1) ^ 2 *
        c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) := hleft.trans hright
  have hdiv : ‖perturbedFixedPoint hc_a hρ_pos hρ h1 hg₁ hrub -
      perturbedFixedPoint hc_a hρ_pos hρ h1 hg₂ hrub‖ ≤
      (c_a * constQ N K T * (‖u₀‖ + 1) ^ 2 *
        c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂)) / (1 - sigmaConst c_a N K u₀ T M) :=
    (le_div_iff₀' h1mσ_pos).mpr hcomb
  exact hdiv.trans_eq (by ring)

/-- **Theorem 1.4** (Chen--Vougalter, `arXiv:2403.07119v1`, Theorem 1.4, (\ref{u12}) and
(\ref{cont})):
Under the assumptions of Theorem 1.3 for $g_1, g_2$, let $u_{p,j} \in B_\rho$ be the unique fixed
point of $\tau_{g_j}$ and let $u_j := u_0 + u_{p,j}$ be the resulting solution of (\ref{p})
for $j = 1, 2$. Then
\[
  \|u_1 - u_2\|_{H^1(\mathbb{R}, \mathbb{R}^N)}
  \le \frac{\sigma}{2 M (1 - \sigma)}
    \bigl(\|u_0\|_{H^1(\mathbb{R}, \mathbb{R}^N)} + 1\bigr)
    \|g_1 - g_2\|_{C^1(I, \mathbb{R}^N)}.
\] -/
theorem theorem_1_4 {c_a : ℝ} (hc_a : IsH1AlgebraConst c_a)
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T)
    (hg₁ : Assumption1_2 N u₀ M g₁) (hg₂ : Assumption1_2 N u₀ M g₂)
    (hrub : SmallnessCondition c_a N K u₀ T ρ M) :
    let u₁ := u₀ + perturbedFixedPoint hc_a hρ_pos hρ h1 hg₁ hrub
    let u₂ := u₀ + perturbedFixedPoint hc_a hρ_pos hρ h1 hg₂ hrub
    ‖u₁ - u₂‖ ≤
      (sigmaConst c_a N K u₀ T M / (2 * M * (1 - sigmaConst c_a N K u₀ T M))) *
        (‖u₀‖ + 1) * c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) := by
  dsimp only
  have hM_ne : M ≠ 0 := (pos_M_of_assumption1_2 hg₁).ne'
  have hu_diff : (u₀ + perturbedFixedPoint hc_a hρ_pos hρ h1 hg₁ hrub) -
      (u₀ + perturbedFixedPoint hc_a hρ_pos hρ h1 hg₂ hrub) =
      perturbedFixedPoint hc_a hρ_pos hρ h1 hg₁ hrub -
      perturbedFixedPoint hc_a hρ_pos hρ h1 hg₂ hrub := by abel
  rw [hu_diff]
  refine (norm_perturbedFixedPoint_sub_le hc_a hρ_pos hρ h1 hg₁ hg₂ hrub).trans_eq ?_
  rw [sigmaConst_def]
  field_simp [hM_ne]

/-- Specialization of Theorem 1.4 to the explicit $H^1(\mathbb{R})$ Banach-algebra constant
$c_a = \sqrt{2}$. -/
theorem theorem_1_4_sqrt_two
    {K : Fin N → W1p (volume : Measure ℝ) ⊤ 1} {u₀ : H1Vec N}
    {T : Fin N → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2)}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {ρ M : ℝ}
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1)
    (h1 : Assumption1_1 N K u₀ T)
    (hg₁ : Assumption1_2 N u₀ M g₁) (hg₂ : Assumption1_2 N u₀ M g₂)
    (hrub : SmallnessCondition (Real.sqrt 2) N K u₀ T ρ M) :
    let u₁ := u₀ + perturbedFixedPoint isH1AlgebraConst_sqrt_two hρ_pos hρ h1 hg₁ hrub
    let u₂ := u₀ + perturbedFixedPoint isH1AlgebraConst_sqrt_two hρ_pos hρ h1 hg₂ hrub
    ‖u₁ - u₂‖ ≤
      (sigmaConst (Real.sqrt 2) N K u₀ T M /
        (2 * M * (1 - sigmaConst (Real.sqrt 2) N K u₀ T M))) *
        (‖u₀‖ + 1) * c1VecNormOn (baseEuclidBall u₀) (g₁ - g₂) :=
  theorem_1_4 isH1AlgebraConst_sqrt_two hρ_pos hρ h1 hg₁ hg₂ hrub

end MainTheorem1_4

/-! ### 3. Concrete Non-Degenerate $N = 2$ Instantiation of Theorems 1.3 and 1.4 -/

section ConcreteWitness

private def lorentzFn (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

private def lorentzDeriv (x : ℝ) : ℝ := -2 * x / (1 + x ^ 2) ^ 2

private lemma hasDerivAt_lorentzFn (x : ℝ) : HasDerivAt lorentzFn (lorentzDeriv x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  have hinv := hd.inv hne
  have heq : -(2 * x) / (1 + x ^ 2) ^ 2 = lorentzDeriv x := by
    unfold lorentzDeriv
    ring
  rwa [heq] at hinv

private lemma continuous_lorentzFn : Continuous lorentzFn := by
  unfold lorentzFn
  fun_prop (disch := intro x; positivity)

private lemma continuous_lorentzDeriv : Continuous lorentzDeriv := by
  unfold lorentzDeriv
  fun_prop (disch := intro x; positivity)

private lemma integrable_lorentzFn : Integrable lorentzFn volume :=
  integrable_inv_one_add_sq

private lemma integrable_lorentzDeriv : Integrable lorentzDeriv volume := by
  refine integrable_lorentzFn.mono' continuous_lorentzDeriv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp [lorentzDeriv, lorentzFn]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hnum : |-2 * x| ≤ 1 + x ^ 2 := by
    rw [abs_mul, _root_.abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  calc |-2 * x / (1 + x ^ 2) ^ 2|
      = |-2 * x| / (1 + x ^ 2) ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hpos)]
    _ ≤ (1 + x ^ 2) / (1 + x ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_pos_of_pos hpos).le
    _ = (1 + x ^ 2)⁻¹ := by
          field_simp [hpos.ne']

private lemma ftc_lorentzFn (a b : ℝ) (_hab : a ≤ b) :
    lorentzFn b - lorentzFn a = ∫ t in a..b, lorentzDeriv t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_lorentzFn t) (continuous_lorentzDeriv.intervalIntegrable a b)).symm

/-- Non-constant $W^{1,1}(\mathbb{R})$ Lorentzian kernel $K_{\mathrm{lor}}(x) = (1 + x^2)^{-1}$. -/
def witnessLorentzKernel : W1p (volume : Measure ℝ) ⊤ 1 :=
  ofRealLineW11 continuous_lorentzFn integrable_lorentzFn integrable_lorentzDeriv ftc_lorentzFn

/-- The Lorentzian kernel $K_{\mathrm{lor}} \in W^{1,1}(\mathbb{R})$ is nonzero. -/
theorem witnessLorentzKernel_ne_zero : witnessLorentzKernel ≠ 0 := by
  intro h0
  have hae1 : (W1p.value witnessLorentzKernel : ℝ → ℝ) =ᵐ[volume] lorentzFn :=
    value_ofRealLineW11_ae continuous_lorentzFn integrable_lorentzFn integrable_lorentzDeriv
      ftc_lorentzFn
  have hae0 : (W1p.value witnessLorentzKernel : ℝ → ℝ) =ᵐ[volume] 0 := by
    have hv0 : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ 1) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    rw [h0, hv0]
    exact (Lp.coeFn_zero ℝ 1 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hzero_ae : lorentzFn =ᵐ[volume] (0 : ℝ → ℝ) := hae1.symm.trans hae0
  have heq : lorentzFn 0 = (0 : ℝ) :=
    congrFun ((continuous_lorentzFn.ae_eq_iff_eq volume continuous_const).mp hzero_ae) 0
  dsimp [lorentzFn] at heq
  norm_num at heq

/-- Non-constant $W^{1,\infty}(\mathbb{R})$ Lorentzian potential
$V_{\mathrm{lor}}(x) = (1 + x^2)^{-1}$. -/
def witnessLorentzPotential : W1p (volume : Measure ℝ) ⊤ ⊤ :=
  ofRealLineW1Infty continuous_lorentzFn
    ⟨1, fun x ↦ by
      dsimp [lorentzFn]
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])⟩
    ⟨1, fun x ↦ by
      dsimp [lorentzDeriv]
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hnum : |-2 * x| ≤ 1 + x ^ 2 := by
        rw [abs_mul, _root_.abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      calc |-2 * x / (1 + x ^ 2) ^ 2|
          = |-2 * x| / (1 + x ^ 2) ^ 2 := by
              rw [abs_div, abs_of_pos (sq_pos_of_pos hpos)]
        _ ≤ (1 + x ^ 2) / (1 + x ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos hpos)]
              nlinarith [sq_nonneg x]⟩
    continuous_lorentzDeriv.aestronglyMeasurable
    ftc_lorentzFn

/-- The Lorentzian potential $V_{\mathrm{lor}} \in W^{1,\infty}(\mathbb{R})$ is nonzero. -/
theorem witnessLorentzPotential_ne_zero : witnessLorentzPotential ≠ 0 := by
  intro h0
  have hae1 : (W1p.value witnessLorentzPotential : ℝ → ℝ) =ᵐ[volume] lorentzFn :=
    value_ofRealLineW1Infty_ae continuous_lorentzFn _ _ _ ftc_lorentzFn
  have hae0 : (W1p.value witnessLorentzPotential : ℝ → ℝ) =ᵐ[volume] 0 := by
    have hv0 : W1p.value (0 : W1p (volume : Measure ℝ) ⊤ ⊤) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    rw [h0, hv0]
    exact (Lp.coeFn_zero ℝ ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hzero_ae : lorentzFn =ᵐ[volume] (0 : ℝ → ℝ) := hae1.symm.trans hae0
  have heq : lorentzFn 0 = (0 : ℝ) :=
    congrFun ((continuous_lorentzFn.ae_eq_iff_eq volume continuous_const).mp hzero_ae) 0
  dsimp [lorentzFn] at heq
  norm_num at heq

/-- Two-component ($N = 2$) kernel family $(K_{\mathrm{lor}}, K_{\mathrm{lor}})$. -/
def witnessKernel : Fin 2 → W1p (volume : Measure ℝ) ⊤ 1 :=
  fun _ ↦ witnessLorentzKernel

/-- Two-component ($N = 2$) multiplication operator family
$(M_{V_{\mathrm{lor}}}, M_{V_{\mathrm{lor}}})$. -/
def witnessOp : Fin 2 → (W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2) :=
  fun _ ↦ w1InftyMulH1L witnessLorentzPotential

/-- Non-degenerate two-component ($N = 2$) base profile
$u_0(x) = (e^{-|x|}, 0)^T \in H^1(\mathbb{R}, \mathbb{R}^2)$. -/
def witnessBase : H1Vec 2 :=
  WithLp.toLp 2 ![realLineExp 0 1 zero_lt_one, 0]

/-- Assumption 1.1 holds for the concrete $N = 2$ system
`(witnessKernel, witnessBase, witnessOp)`. -/
theorem witness_assumption1_1 : Assumption1_1 2 witnessKernel witnessBase witnessOp :=
  assumption1_1_of_w1InftyMul
    (fun _ ↦ witnessLorentzKernel_ne_zero)
    ⟨0, by
      intro h0
      have h0' : realLineExp 0 1 zero_lt_one = 0 := h0
      have hval := realLineEval_realLineExp 0 1 zero_lt_one 0
      rw [h0', realLineEval_zero] at hval
      norm_num at hval⟩
    (fun _ ↦ witnessLorentzPotential_ne_zero)

private noncomputable def witnessCouplingConst : ℝ :=
  1 / (48 * Real.sqrt 2 * (‖witnessBase‖ + 1) ^ 4 * constQ 2 witnessKernel witnessOp + 100)

private lemma witnessCouplingConst_pos : 0 < witnessCouplingConst := by
  have hQ : 0 ≤ constQ 2 witnessKernel witnessOp := Real.sqrt_nonneg _
  dsimp [witnessCouplingConst]
  positivity

/-- First concrete quadratic nonlinearity $g_1(z_0, z_1) = \varepsilon (z_0^2, z_0 z_1)^T$
on $\mathbb{R}^2$. -/
def witnessG₁ (z : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![witnessCouplingConst * (z 0 ^ 2), witnessCouplingConst * (z 0 * z 1)]

/-- Second concrete quadratic nonlinearity $g_2(z_0, z_1) = \varepsilon (z_0 z_1, z_1^2)^T$
on $\mathbb{R}^2$. -/
def witnessG₂ (z : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![witnessCouplingConst * (z 0 * z 1), witnessCouplingConst * (z 1 ^ 2)]

private lemma contDiff_coord_zero :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).of_le le_top

private lemma contDiff_coord_one :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).of_le le_top

private lemma contDiff_witnessG₁ (m : Fin 2) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ witnessG₁ z m) := by
  fin_cases m
  · simpa [witnessG₁] using (contDiff_coord_zero.pow 2).const_smul witnessCouplingConst
  · simpa [witnessG₁] using
      (contDiff_coord_zero.mul contDiff_coord_one).const_smul witnessCouplingConst

private lemma contDiff_witnessG₂ (m : Fin 2) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ witnessG₂ z m) := by
  fin_cases m
  · simpa [witnessG₂] using
      (contDiff_coord_zero.mul contDiff_coord_one).const_smul witnessCouplingConst
  · simpa [witnessG₂] using (contDiff_coord_one.pow 2).const_smul witnessCouplingConst

private def witnessProbeVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 4]

private lemma witnessBase_norm_ge_one : 1 ≤ ‖witnessBase‖ := by
  have h1 : |realLineEval (witnessBase 0) 0| ≤ (Real.sqrt 2)⁻¹ * ‖witnessBase 0‖ :=
    abs_realLineEval_le_inv_sqrt_two_mul_norm _ 0
  have hval : realLineEval (witnessBase 0) 0 = 1 := by
    change realLineEval (realLineExp 0 1 zero_lt_one) 0 = 1
    rw [realLineEval_realLineExp]
    simp
  rw [hval, abs_one] at h1
  have h2 : Real.sqrt 2 ≤ ‖witnessBase 0‖ := by
    calc Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
      _ ≤ Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * ‖witnessBase 0‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
      _ = ‖witnessBase 0‖ := by
          rw [← _root_.mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul]
  have h3 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  exact h3.trans (h2.trans (norm_comp_le_norm_h1Vec witnessBase 0))

private lemma witnessProbeVec_mem_ball : witnessProbeVec ∈ baseEuclidBall witnessBase := by
  rw [baseEuclidBall_def, Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖witnessProbeVec‖ ≤ 1 := by
    have hsq : ‖witnessProbeVec‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [witnessProbeVec, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg witnessProbeVec]
  have hrad : 1 ≤ baseEuclidBallRadius witnessBase := by
    rw [baseEuclidBallRadius_def]
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv : (1 : ℝ) / 2 ≤ (Real.sqrt 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsq2
    have hb : 2 ≤ ‖witnessBase‖ + 1 := by linarith [witnessBase_norm_ge_one]
    nlinarith [norm_nonneg witnessBase]
  exact hnorm.trans hrad

private lemma abs_coord_le_of_mem_baseEuclidBall {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ baseEuclidBall witnessBase) (k : Fin 2) :
    |z k| ≤ baseEuclidBallRadius witnessBase := by
  rw [baseEuclidBall_def, Metric.mem_closedBall, dist_zero_right] at hz
  have hk : |z k| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  exact hk.trans hz

private lemma hasFDerivAt_witnessG₁_zero (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ witnessG₁ w 0)
      ((witnessCouplingConst * (2 * z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
  have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).pow 2).const_smul
    witnessCouplingConst
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv ?_
  · simp [witnessG₁]
  · ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      EuclideanSpace.proj, PiLp.proj_apply]
    ring

private lemma hasFDerivAt_witnessG₁_one (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ witnessG₁ w 1)
      (witnessCouplingConst • (z 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
        z 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z := by
  have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z))).const_smul
    witnessCouplingConst
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv ?_
  · simp [witnessG₁]
  · ext v
    simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]

private lemma hasFDerivAt_witnessG₂_zero (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ witnessG₂ w 0)
      (witnessCouplingConst • (z 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
        z 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z := by
  have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z))).const_smul
    witnessCouplingConst
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv ?_
  · simp [witnessG₂]
  · ext v
    simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]

private lemma hasFDerivAt_witnessG₂_one (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ witnessG₂ w 1)
      ((witnessCouplingConst * (2 * z 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
  have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)).pow 2).const_smul
    witnessCouplingConst
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_fderiv ?_
  · simp [witnessG₂]
  · ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      EuclideanSpace.proj, PiLp.proj_apply]
    ring

private lemma c1VecNormOn_witnessG₁_le :
    c1VecNormOn (baseEuclidBall witnessBase) witnessG₁ ≤
      witnessCouplingConst * (6 * (baseEuclidBallRadius witnessBase + 1) ^ 2) := by
  set I := baseEuclidBall witnessBase
  set R := baseEuclidBallRadius witnessBase
  have hR : 0 < R := baseEuclidBallRadius_pos witnessBase
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_baseEuclidBall witnessBase
  have hc : 0 ≤ witnessCouplingConst := witnessCouplingConst_pos.le
  have hcomp0 : c1ScalarNormOn I (fun z ↦ witnessG₁ z 0) ≤
      witnessCouplingConst * (3 * (R + 1) ^ 2) := by
    have h0 : c0NormOn I (fun z ↦ witnessG₁ z 0) ≤ witnessCouplingConst * R ^ 2 := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hz0 := abs_coord_le_of_mem_baseEuclidBall hz 0
      have hsq : |z 0| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz0 2
      simp only [witnessG₁, Matrix.cons_val_zero, abs_mul, abs_of_pos witnessCouplingConst_pos,
        abs_pow]
      exact mul_le_mul_of_nonneg_left hsq hc
    have hp0 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₁ z 0) 0) ≤
        witnessCouplingConst * (2 * R) := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₁_zero z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₁ w 0) 0 z =
          witnessCouplingConst * (2 * z 0) := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, abs_mul, abs_of_pos witnessCouplingConst_pos, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_coord_le_of_mem_baseEuclidBall hz 0) (by norm_num)) hc
    have hp1 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₁ z 0) 1) = 0 := by
      refine le_antisymm ?_ (c0NormOn_nonneg I _)
      refine c0NormOn_le_of_forall_le le_rfl fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₁_zero z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₁ w 0) 1 z = 0 := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, _root_.abs_zero]
    rw [c1ScalarNormOn_def, Fin.sum_univ_two, hp1]
    nlinarith [sq_nonneg (R - 1)]
  have hcomp1 : c1ScalarNormOn I (fun z ↦ witnessG₁ z 1) ≤
      witnessCouplingConst * (3 * (R + 1) ^ 2) := by
    have h0 : c0NormOn I (fun z ↦ witnessG₁ z 1) ≤ witnessCouplingConst * R ^ 2 := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hz0 := abs_coord_le_of_mem_baseEuclidBall hz 0
      have hz1 := abs_coord_le_of_mem_baseEuclidBall hz 1
      simp only [witnessG₁, Matrix.cons_val_one, Matrix.cons_val_zero,
        abs_mul, abs_of_pos witnessCouplingConst_pos]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hz0 hz1 (abs_nonneg _) hR.le).trans_eq (sq R).symm) hc
    have hp0 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₁ z 1) 0) ≤
        witnessCouplingConst * R := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₁_one z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₁ w 1) 0 z =
          witnessCouplingConst * z 1 := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, abs_mul, abs_of_pos witnessCouplingConst_pos]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_of_mem_baseEuclidBall hz 1) hc
    have hp1 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₁ z 1) 1) ≤
        witnessCouplingConst * R := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₁_one z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₁ w 1) 1 z =
          witnessCouplingConst * z 0 := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, abs_mul, abs_of_pos witnessCouplingConst_pos]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_of_mem_baseEuclidBall hz 0) hc
    rw [c1ScalarNormOn_def, Fin.sum_univ_two]
    nlinarith [sq_nonneg (R - 1)]
  rw [c1VecNormOn_def, Fin.sum_univ_two]
  linarith

private lemma c1VecNormOn_witnessG₂_le :
    c1VecNormOn (baseEuclidBall witnessBase) witnessG₂ ≤
      witnessCouplingConst * (6 * (baseEuclidBallRadius witnessBase + 1) ^ 2) := by
  set I := baseEuclidBall witnessBase
  set R := baseEuclidBallRadius witnessBase
  have hR : 0 < R := baseEuclidBallRadius_pos witnessBase
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_baseEuclidBall witnessBase
  have hc : 0 ≤ witnessCouplingConst := witnessCouplingConst_pos.le
  have hcomp0 : c1ScalarNormOn I (fun z ↦ witnessG₂ z 0) ≤
      witnessCouplingConst * (3 * (R + 1) ^ 2) := by
    have h0 : c0NormOn I (fun z ↦ witnessG₂ z 0) ≤ witnessCouplingConst * R ^ 2 := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hz0 := abs_coord_le_of_mem_baseEuclidBall hz 0
      have hz1 := abs_coord_le_of_mem_baseEuclidBall hz 1
      simp only [witnessG₂, Matrix.cons_val_zero, abs_mul, abs_of_pos witnessCouplingConst_pos]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hz0 hz1 (abs_nonneg _) hR.le).trans_eq (sq R).symm) hc
    have hp0 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₂ z 0) 0) ≤
        witnessCouplingConst * R := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₂_zero z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₂ w 0) 0 z =
          witnessCouplingConst * z 1 := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, abs_mul, abs_of_pos witnessCouplingConst_pos]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_of_mem_baseEuclidBall hz 1) hc
    have hp1 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₂ z 0) 1) ≤
        witnessCouplingConst * R := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₂_zero z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₂ w 0) 1 z =
          witnessCouplingConst * z 0 := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, abs_mul, abs_of_pos witnessCouplingConst_pos]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_of_mem_baseEuclidBall hz 0) hc
    rw [c1ScalarNormOn_def, Fin.sum_univ_two]
    nlinarith [sq_nonneg (R - 1)]
  have hcomp1 : c1ScalarNormOn I (fun z ↦ witnessG₂ z 1) ≤
      witnessCouplingConst * (3 * (R + 1) ^ 2) := by
    have h0 : c0NormOn I (fun z ↦ witnessG₂ z 1) ≤ witnessCouplingConst * R ^ 2 := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hz1 := abs_coord_le_of_mem_baseEuclidBall hz 1
      have hsq : |z 1| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz1 2
      simp only [witnessG₂, Matrix.cons_val_one, Matrix.cons_val_zero,
        abs_mul, abs_of_pos witnessCouplingConst_pos, abs_pow]
      exact mul_le_mul_of_nonneg_left hsq hc
    have hp0 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₂ z 1) 0) = 0 := by
      refine le_antisymm ?_ (c0NormOn_nonneg I _)
      refine c0NormOn_le_of_forall_le le_rfl fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₂_one z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₂ w 1) 0 z = 0 := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, _root_.abs_zero]
    have hp1 : c0NormOn I (euclidPartialDerivOn I (fun z ↦ witnessG₂ z 1) 1) ≤
        witnessCouplingConst * (2 * R) := by
      refine c0NormOn_le_of_forall_le (by positivity) fun z hz ↦ ?_
      have hd := hasFDerivAt_witnessG₂_one z
      have hfw : euclidPartialDerivOn I (fun w ↦ witnessG₂ w 1) 1 z =
          witnessCouplingConst * (2 * z 1) := by
        rw [euclidPartialDerivOn_def, hd.hasFDerivWithinAt.fderivWithin (huniq z hz)]
        simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hfw, abs_mul, abs_of_pos witnessCouplingConst_pos, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_coord_le_of_mem_baseEuclidBall hz 1) (by norm_num)) hc
    rw [c1ScalarNormOn_def, Fin.sum_univ_two, hp0]
    nlinarith [sq_nonneg (R - 1)]
  rw [c1VecNormOn_def, Fin.sum_univ_two]
  linarith

/-- Uniform $C^1(I, \mathbb{R}^2)$ ball radius $M_{\mathrm{wit}}$ for the concrete $N = 2$
non-degenerate system. -/
noncomputable def witnessRadiusM : ℝ :=
  witnessCouplingConst * (6 * (baseEuclidBallRadius witnessBase + 1) ^ 2)

/-- Assumption 1.2 holds for `witnessG₁` with radius `witnessRadiusM`. -/
theorem witness_assumption1_2_g1 :
    Assumption1_2 2 witnessBase witnessRadiusM witnessG₁ where
  map_zero := fun m ↦ by fin_cases m <;> simp [witnessG₁]
  mem_ball := mem_c1VecClosedBall_iff.mpr
    ⟨fun m ↦ (contDiff_witnessG₁ m).contDiffOn, c1VecNormOn_witnessG₁_le⟩
  exists_ne_zero := ⟨0, witnessProbeVec, witnessProbeVec_mem_ball, by
    have hc := witnessCouplingConst_pos.ne'
    simp [witnessG₁, witnessProbeVec, hc]⟩

/-- Assumption 1.2 holds for `witnessG₂` with radius `witnessRadiusM`. -/
theorem witness_assumption1_2_g2 :
    Assumption1_2 2 witnessBase witnessRadiusM witnessG₂ where
  map_zero := fun m ↦ by fin_cases m <;> simp [witnessG₂]
  mem_ball := mem_c1VecClosedBall_iff.mpr
    ⟨fun m ↦ (contDiff_witnessG₂ m).contDiffOn, c1VecNormOn_witnessG₂_le⟩
  exists_ne_zero := ⟨0, witnessProbeVec, witnessProbeVec_mem_ball, by
    have hc := witnessCouplingConst_pos.ne'
    simp [witnessG₂, witnessProbeVec, hc]⟩

/-- The smallness condition (\ref{rub}) holds for the concrete $N = 2$ system with $\rho = 1$ and
$c_a = \sqrt{2}$. -/
theorem witness_smallness :
    SmallnessCondition (Real.sqrt 2) 2 witnessKernel witnessBase witnessOp 1 witnessRadiusM := by
  rw [SmallnessCondition_def, witnessRadiusM]
  set R := baseEuclidBallRadius witnessBase
  have hR_le : R ≤ ‖witnessBase‖ + 1 := by
    dsimp only [R]
    rw [baseEuclidBallRadius_def]
    have hinv : (Real.sqrt 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    nlinarith [norm_nonneg witnessBase]
  have hR_sq : 6 * (R + 1) ^ 2 ≤ 24 * (‖witnessBase‖ + 1) ^ 2 := by
    have h1 : R + 1 ≤ 2 * (‖witnessBase‖ + 1) := by linarith [norm_nonneg witnessBase]
    have h2 : (R + 1) ^ 2 ≤ (2 * (‖witnessBase‖ + 1)) ^ 2 := by
      refine pow_le_pow_left₀ ?_ h1 2
      have hR_nn : 0 ≤ R := (baseEuclidBallRadius_pos witnessBase).le
      linarith
    nlinarith
  have hQ : 0 ≤ constQ 2 witnessKernel witnessOp := Real.sqrt_nonneg _
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hc_pos : 0 < witnessCouplingConst := witnessCouplingConst_pos
  set B := Real.sqrt 2 * (‖witnessBase‖ + 1) ^ 4 * constQ 2 witnessKernel witnessOp
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hdenom_pos : 0 < 48 * B + 100 := by positivity
  have hprod_le : witnessCouplingConst * (48 * B) ≤ 1 := by
    have heq : witnessCouplingConst = 1 / (48 * B + 100) := by
      dsimp [witnessCouplingConst, B]
      ring_nf
    rw [heq, one_div_mul_eq_div, div_le_one hdenom_pos]
    linarith
  have hlhs : Real.sqrt 2 * (witnessCouplingConst * (6 * (R + 1) ^ 2)) *
      (‖witnessBase‖ + 1) ^ 2 * constQ 2 witnessKernel witnessOp ≤
      witnessCouplingConst * (24 * B) := by
    have hfac : 0 ≤ Real.sqrt 2 * witnessCouplingConst * (‖witnessBase‖ + 1) ^ 2 *
        constQ 2 witnessKernel witnessOp := by positivity
    calc Real.sqrt 2 * (witnessCouplingConst * (6 * (R + 1) ^ 2)) *
          (‖witnessBase‖ + 1) ^ 2 * constQ 2 witnessKernel witnessOp
        = (Real.sqrt 2 * witnessCouplingConst * (‖witnessBase‖ + 1) ^ 2 *
            constQ 2 witnessKernel witnessOp) * (6 * (R + 1) ^ 2) := by ring
      _ ≤ (Real.sqrt 2 * witnessCouplingConst * (‖witnessBase‖ + 1) ^ 2 *
            constQ 2 witnessKernel witnessOp) * (24 * (‖witnessBase‖ + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hR_sq hfac
      _ = witnessCouplingConst * (24 * B) := by dsimp [B]; ring
  linarith

/-- Joint non-vacuity and concrete instantiation of Theorems 1.3 and 1.4 on the non-degenerate
$N = 2$ Lorentzian-potential / Lorentzian-kernel quadratic integral system with distinct
nonlinearities $g_1 \ne g_2$. -/
theorem witness_satisfies_theorem_1_3_and_1_4 :
    witnessG₁ ≠ witnessG₂ ∧
    ∃ u₁ u₂ : H1Vec 2,
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      IsQuadraticSystemSolutionPointwise 2 witnessKernel witnessBase witnessOp witnessG₁ u₁ ∧
      IsQuadraticSystemSolutionPointwise 2 witnessKernel witnessBase witnessOp witnessG₂ u₂ ∧
      ‖u₁ - u₂‖ ≤
        (sigmaConst (Real.sqrt 2) 2 witnessKernel witnessBase witnessOp witnessRadiusM /
          (2 * witnessRadiusM *
            (1 - sigmaConst (Real.sqrt 2) 2 witnessKernel witnessBase witnessOp
              witnessRadiusM))) *
          (‖witnessBase‖ + 1) *
          c1VecNormOn (baseEuclidBall witnessBase) (witnessG₁ - witnessG₂) := by
  have hg_ne : witnessG₁ ≠ witnessG₂ := by
    intro heq
    have hval := congrFun (congrFun heq witnessProbeVec) 0
    have hc := witnessCouplingConst_pos.ne'
    simp [witnessG₁, witnessG₂, witnessProbeVec, hc] at hval
    norm_num at hval
  have h1 := witness_assumption1_1
  have hg1 := witness_assumption1_2_g1
  have hg2 := witness_assumption1_2_g2
  have hrub := witness_smallness
  set u_p1 := perturbedFixedPoint isH1AlgebraConst_sqrt_two zero_lt_one le_rfl h1 hg1 hrub
  set u_p2 := perturbedFixedPoint isH1AlgebraConst_sqrt_two zero_lt_one le_rfl h1 hg2 hrub
  obtain ⟨_, _, _, hq1⟩ := perturbedFixedPoint_spec isH1AlgebraConst_sqrt_two zero_lt_one le_rfl
    h1 hg1 hrub
  obtain ⟨_, _, _, hq2⟩ := perturbedFixedPoint_spec isH1AlgebraConst_sqrt_two zero_lt_one le_rfl
    h1 hg2 hrub
  refine ⟨hg_ne, witnessBase + u_p1, witnessBase + u_p2,
    resultingSolution_ne_zero h1 hq1, resultingSolution_ne_zero h1 hq2, hq1, hq2, ?_⟩
  exact theorem_1_4_sqrt_two zero_lt_one le_rfl h1 hg1 hg2 hrub

end ConcreteWitness

end Papers.arxiv_2403_07119
