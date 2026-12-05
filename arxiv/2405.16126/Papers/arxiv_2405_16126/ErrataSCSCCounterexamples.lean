module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.LowerBoundsCC
public import Papers.arxiv_2405_16126.LowerBoundsSCSC
public import Papers.arxiv_2405_16126.LowerBoundsSCSCCommCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalization Notes 6a (SCSC) and 7a–7c Counterexamples

Machine-checked counterexamples on canonical carriers for verified SCSC lower-bound edge-case
discrepancies (`erratum6a_scsc_rowSplit_fails_componentwise_SS`, `erratum7a`–`erratum7c`) in
`main.tex` (`arXiv:2405.16126`).

## Main declarations

- `Papers.arxiv_2405_16126.erratum6a_scsc_rowSplit_fails_componentwise_SS`: refutes
  componentwise second-order similarity for the SCSC row-split construction `scscCommObj`
  (`main.tex` `\label{eq121-badfi}`).
- `Papers.arxiv_2405_16126.erratum7a_L_eq_mu_affine_collapse`: proves that any $\mu$-smooth
  $\mu$-strongly-monotone operator on a real inner-product space collapses to $\mu z + F(0)$.
- `Papers.arxiv_2405_16126.erratum7b_appendixF_exponent_fails_large_alpha`: refutes Lemma
  `\label{lem:lower-scsc-001}` at $\alpha = 100$ when $\delta < \sqrt{n}\mu$.
- `Papers.arxiv_2405_16126.erratum7c_antidiag_breaks_zero_chain3_and_smoothness`: refutes
  Appendix F's anti-diagonal $\tilde{A}$ zero-chain and $L$-smoothness claims.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`) and documented in
`Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`).

## Formalization notes

All statements verified on canonical carriers under standard Lean axioms.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### SCSC Lower-Bound Edge-Case Counterexamples (Notes 6a-SCSC and 7a–7c) -/

/-- **Note 6a Counterexample (SCSC)** (Appendix F.1 `\label{eq121-badfi}`): for $n = 100$,
$d = 3$, $\mu = \delta = b_0 = 1$, the row-split SCSC construction `scscCommObj` scales local
operators by $\sqrt{n}\delta / 4 = 5/2$, violating componentwise
`IsSecondOrderSimilar (scscCommObj ...) δ` at node `i = 1` with $z = (0, e_0)$
($\|(F_1(z) - F(z)) - (F_1(0) - F(0))\| = 99/40 > 1 = \delta \|z\|$). -/
theorem erratum6a_scsc_rowSplit_fails_componentwise_SS :
    ¬ IsSecondOrderSimilar (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1) 1 := by
  intro hss
  have hlip := lipschitz_sub_avgSaddleOp_of_secondOrderSimilar hss ⟨1, by norm_num⟩
    (mkZ 0 (stdBasis0 3)) 0
  have h100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he0_norm : ‖stdBasis0 3‖ = 1 := by
    have hsq : ‖stdBasis0 3‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [stdBasis0_apply]
    nlinarith [norm_nonneg (stdBasis0 3)]
  have hz_norm : ‖mkZ (0 : Vec 3) (stdBasis0 3) - 0‖ = 1 := by
    have hsq : ‖mkZ (0 : Vec 3) (stdBasis0 3) - 0‖ ^ 2 = 1 := by
      rw [sub_zero, norm_mkZ_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
        he0_norm, one_pow]
    nlinarith [norm_nonneg (mkZ (0 : Vec 3) (stdBasis0 3) - 0)]
  have hup0 : upperBidiagMul (stdBasis0 3) = stdBasis0 3 := by
    apply WithLp.ofLp_injective 2; ext j
    simp only [upperBidiagMul_apply, stdBasis0_apply]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · by_cases hlt : j.val + 1 < 3
      · simp [hj0, hlt]
      · simp [hj0, hlt]
  have hmask0 :
      maskedUpperBidiag (scscCommPred (by norm_num : 3 ≤ 100) ⟨1, by norm_num⟩) 3
          (stdBasis0 3) =
        stdBasis0 3 := by
    rw [maskedUpperBidiag_apply, hup0]
    apply WithLp.ofLp_injective 2; ext j
    rw [coordMask_apply]
    by_cases hj0 : j.val = 0
    · have hown0 : scscCommPred (by norm_num : 3 ≤ 100) ⟨1, by norm_num⟩ j.val := by
        rw [hj0]; exact Fin.ext rfl
      split_ifs; rfl
    · simp [hj0, stdBasis0_apply]
  have h0fst : (0 : SaddleSpace (Vec 3) (Vec 3)).fst = 0 := rfl
  have h0snd : (0 : SaddleSpace (Vec 3) (Vec 3)).snd = 0 := rfl
  have hF1 :
      canonicalSaddleOp (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩)
          (mkZ 0 (stdBasis0 3)) -
        canonicalSaddleOp (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩)
          0 =
      mkZ ((5 / 2 : ℝ) • stdBasis0 3) (stdBasis0 3) := by
    have hsub :
        canonicalSaddleOp
            (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩)
            (mkZ 0 (stdBasis0 3)) -
          canonicalSaddleOp
            (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩) 0 =
        mkZ (scscCommMat (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩
            ((mkZ (0 : Vec 3) (stdBasis0 3)).snd - (0 : SaddleSpace (Vec 3) (Vec 3)).snd))
          (-(scscCommMatT (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩
            ((mkZ (0 : Vec 3) (stdBasis0 3)).fst - (0 : SaddleSpace (Vec 3) (Vec 3)).fst))) +
          (1 : ℝ) • (mkZ (0 : Vec 3) (stdBasis0 3) - 0) :=
      canonicalSaddleOp_quadBilinear_sub
        (scscCommMat_adj (by norm_num : 3 ≤ 100) 1 ⟨1, by norm_num⟩ (d := 3)) 1
        (scscCommLin (by norm_num : 3 ≤ 100) 1 ⟨1, by norm_num⟩) (mkZ 0 (stdBasis0 3)) 0
    have hmat_val :
        scscCommMat (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩ (stdBasis0 3) =
          (5 / 2 : ℝ) • stdBasis0 3 := by
      change (Real.sqrt (100 : ℕ) * (1 : ℝ) / 4) •
          maskedUpperBidiag (scscCommPred (by norm_num : 3 ≤ 100) ⟨1, by norm_num⟩) 3
            (stdBasis0 3) = _
      have hscale : Real.sqrt (100 : ℕ) * (1 : ℝ) / 4 = (5 / 2 : ℝ) := by
        rw [Nat.cast_ofNat, h100]; norm_num
      rw [hmask0, hscale]
    rw [hsub, h0fst, h0snd]
    simp only [mkZ_fst, mkZ_snd, sub_self, sub_zero, map_zero, neg_zero, one_smul,
      mkZ_add, add_zero, zero_add, hmat_val]
  have hFavg :
      canonicalSaddleOp (avgObjective (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1))
          (mkZ 0 (stdBasis0 3)) -
        canonicalSaddleOp (avgObjective (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1))
          0 =
      mkZ ((1 / 40 : ℝ) • stdBasis0 3) (stdBasis0 3) := by
    have havg_scale : (1 : ℝ) / (4 * Real.sqrt (100 : ℕ)) = (1 / 40 : ℝ) := by
      rw [Nat.cast_ofNat, h100]; norm_num
    rw [avgObjective_scscCommObj (by norm_num : 3 ≤ 100) 1 1 1 (d := 3), havg_scale,
      canonicalSaddleOp_quadBilinear_sub (inner_smul_upperBidiagCLM (d := 3) (1 / 40)) 1 1
        (mkZ 0 (stdBasis0 3)) 0,
      h0fst, h0snd]
    simp only [mkZ_fst, mkZ_snd, sub_self, sub_zero, map_zero, neg_zero, one_smul,
      mkZ_add, add_zero, zero_add, smul_apply, upperBidiagCLM_apply, hup0]
  have hdiff_eq :
      (canonicalSaddleOp (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩)
            (mkZ 0 (stdBasis0 3)) -
          canonicalSaddleOp (avgObjective (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1))
            (mkZ 0 (stdBasis0 3))) -
        (canonicalSaddleOp (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩)
            0 -
          canonicalSaddleOp (avgObjective (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1))
            0) =
      mkZ ((99 / 40 : ℝ) • stdBasis0 3) 0 := by
    rw [show ∀ a b c d : SaddleSpace (Vec 3) (Vec 3), (a - b) - (c - d) = (a - c) - (b - d) by
        intros; abel,
      hF1, hFavg, mkZ_sub, sub_self, ← sub_smul,
      show (5 / 2 : ℝ) - 1 / 40 = 99 / 40 by norm_num]
  rw [hdiff_eq, hz_norm, one_mul] at hlip
  have hsq : (1 : ℝ) ^ 2 < ‖mkZ ((99 / 40 : ℝ) • stdBasis0 3) (0 : Vec 3)‖ ^ 2 := by
    rw [norm_mkZ_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 40), he0_norm, mul_one]
    norm_num
  have hlt : (1 : ℝ) < ‖mkZ ((99 / 40 : ℝ) • stdBasis0 3) (0 : Vec 3)‖ := by
    nlinarith [norm_nonneg (mkZ ((99 / 40 : ℝ) • stdBasis0 3) (0 : Vec 3))]
  linarith

/-- **Note 7a Counterexample** (Section 5.2, `thm:lowerboundKscsc` & `thm:lowerboundGG2scsc`):
for any real Hilbert space $E$ and any $L = \mu > 0$, if $F : E \to E$ is $\mu$-smooth and
$\mu$-strongly monotone, then $F(z) = \mu z + F(0)$ for all $z \in E$, so $z^* = -\mu^{-1} F(0)$
is solved in $1$ gradient call at $0$. -/
theorem erratum7a_L_eq_mu_affine_collapse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) {F : E → E}
    (hsmooth : ∀ z₁ z₂, ‖F z₁ - F z₂‖ ≤ μ * ‖z₁ - z₂‖)
    (hstrong : ∀ z₁ z₂, μ * ‖z₁ - z₂‖ ^ 2 ≤ inner ℝ (F z₁ - F z₂) (z₁ - z₂)) (z : E) :
    F z = μ • z + F 0 ∧ F (-μ⁻¹ • F 0) = 0 := by
  have haff : ∀ w : E, F w = μ • w + F 0 := fun w ↦ by
    have hw1 := hsmooth w 0; have hw2 := hstrong w 0; rw [sub_zero] at hw1 hw2
    have hwsq : ‖(F w - F 0) - μ • w‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, inner_smul_right]
      have hsm : ‖F w - F 0‖ ^ 2 ≤ μ ^ 2 * ‖w‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hw1; nlinarith
      nlinarith
    have hwz : (F w - F 0) - μ • w = 0 :=
      norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg ((F w - F 0) - μ • w)])
        (norm_nonneg _))
    exact eq_add_of_sub_eq (sub_eq_zero.mp hwz)
  refine ⟨haff z, ?_⟩
  rw [haff (-μ⁻¹ • F 0), smul_smul, mul_neg, mul_inv_cancel₀ hμ.ne', neg_one_smul, neg_add_cancel]

/-- **Note 7b Counterexample** (Appendix F `\label{lem:lower-scsc-001}`): for $\alpha = 100$
(arising e.g. from $n = 100, \mu = 1, \delta = 4$),
$16 / (1 + \sqrt{1/100 + 1}) < 2 \log(q(100)^{-1})$,
strictly violating Lemma `\label{lem:lower-scsc-001}` when $\delta < \sqrt{n}\mu$. -/
theorem erratum7b_appendixF_exponent_fails_large_alpha :
    16 / (1 + Real.sqrt (1 / (100 : ℝ) + 1)) < 2 * Real.log (tridiagDecayRate 100)⁻¹ := by
  have hsqrt1 : (1 : ℝ) < Real.sqrt (1 / 100 + 1) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hLHS : 16 / (1 + Real.sqrt (1 / 100 + 1)) < 8 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hrad : (101 : ℝ) < Real.sqrt 10400 := by
    rw [show (101 : ℝ) = Real.sqrt (101 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_gt : (101 : ℝ) < (tridiagDecayRate 100)⁻¹ := by
    rw [inv_tridiagDecayRate_eq (by norm_num : (0 : ℝ) < 100)]
    have heq : (100 : ℝ) ^ 2 + 4 * 100 = 10400 := by norm_num
    rw [heq]; linarith
  have hexp_lt : Real.exp 4 < 101 := by
    have h4 := Real.exp_one_lt_d9
    have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hpow]
    have h2 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
    norm_num at h2; linarith
  have hlog : 4 < Real.log (tridiagDecayRate 100)⁻¹ := by
    rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) (lt_trans hexp_lt hinv_gt)
  linarith

/-- **Note 7c Counterexample** (Appendix F `\label{lem:zero-chain3}` & `\label{eq123-badf}`):
in dimension $d = 3$, the paper's literal anti-diagonal operator $\tilde{A}$ satisfies:
(1) $x = e_0 \in \mathcal{F}_1$ has $(\tilde{A}^\top x)_2 = 1 \ne 0$, so $\tilde{A}^\top x \notin
\mathcal{F}_2$; and (2) for $L = 2, \mu = 1$, $F(x, y) = (\frac{L}{2}\tilde{A} y + \mu x,
-\frac{L}{2}\tilde{A}^\top x + \mu y)$ violates `IsSmoothOp F L` at $z = (0, (1, -2, 2))$ since
$\|F(z) - F(0)\|^2 = 38 > 36 = L^2 \|z\|^2$. -/
theorem erratum7c_antidiag_breaks_zero_chain3_and_smoothness :
    let antiDiag : Vec 3 → Vec 3 := fun v ↦
      WithLp.toLp 2 ![v.ofLp 2, v.ofLp 1 - v.ofLp 2, v.ofLp 0 - v.ofLp 1]
    let L : ℝ := 2
    let μ : ℝ := 1
    let F : SaddleSpace (Vec 3) (Vec 3) → SaddleSpace (Vec 3) (Vec 3) := fun z ↦
      mkZ ((L / 2) • antiDiag z.snd + μ • z.fst) (-((L / 2) • antiDiag z.fst) + μ • z.snd)
    inZeroChain 1 (stdBasis0 3) ∧ ¬ inZeroChain 2 (antiDiag (stdBasis0 3)) ∧ ¬ IsSmoothOp F L := by
  intro antiDiag L μ F
  have hchain0 : inZeroChain 1 (stdBasis0 3) := fun j hj ↦ by
    simp [stdBasis0_apply, show j.val ≠ 0 by omega]
  have hnot_chain : ¬ inZeroChain 2 (antiDiag (stdBasis0 3)) := fun h ↦ by
    have hz := h ⟨2, by norm_num⟩ (le_refl 2)
    simp [antiDiag, stdBasis0_apply] at hz
  refine ⟨hchain0, hnot_chain, fun hsm ↦ ?_⟩
  let y : Vec 3 := WithLp.toLp 2 ![1, -2, 2]
  let w : Vec 3 := WithLp.toLp 2 ![2, -4, 3]
  let z : SaddleSpace (Vec 3) (Vec 3) := mkZ 0 y
  have hspec := hsm z 0
  have hF0 : F 0 = 0 := by
    apply saddleSpace_ext <;> apply WithLp.ofLp_injective 2 <;> ext j <;>
      fin_cases j <;> simp [F, antiDiag]
  have hFz : F z = mkZ w y := by
    apply saddleSpace_ext <;> apply WithLp.ofLp_injective 2 <;> ext j <;>
      fin_cases j <;> simp [F, z, y, w, antiDiag, L, μ] <;> norm_num
  rw [hF0, sub_zero, sub_zero, hFz] at hspec
  have hL_sq : (L * ‖z‖) ^ 2 = 36 := by
    rw [mul_pow, norm_mkZ_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [y, L]; norm_num
  have hF_sq : ‖mkZ w y‖ ^ 2 = 38 := by
    rw [norm_mkZ_sq, EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq y,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [w, y]; norm_num
  have hsq : ‖mkZ w y‖ ^ 2 ≤ (L * ‖z‖) ^ 2 := by
    have hm := mul_self_le_mul_self (norm_nonneg _) hspec
    simpa only [sq] using hm
  linarith

end Papers.arxiv_2405_16126
