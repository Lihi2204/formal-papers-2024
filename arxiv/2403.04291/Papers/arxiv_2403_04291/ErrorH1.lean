module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenghua Tong, Yongyong Cai, "Positivity
   preserving and mass conservative projection method for the Poisson-Nernst-Planck equation",
   arXiv:2403.04291, https://arxiv.org/abs/2403.04291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04291.Grid
public import Papers.arxiv_2403_04291.Continuous
public import Papers.arxiv_2403_04291.Projection
public import Papers.arxiv_2403_04291.Truncation
public import Papers.arxiv_2403_04291.TruncationH1
public import Papers.arxiv_2403_04291.SchemeH1

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete $H^1$ Error Analysis of the CNFDP2 Scheme (Section 4)

Section 4 error analysis for CNFDP2 (`arXiv:2403.04291`): biased error functions, discrete error
equations, Lemma 4.3, discrete product-rule $L^2$ nonlinear estimates for
`divAvgGrad`, the $H^1$ energy method with discrete Grönwall induction, and Theorem 4.4
(second-order discrete $H^1$ convergence for ion concentrations and discrete vector $H^1$
convergence for the electric potential).

## Source correspondence

* `PNP_mp_arxiv.tex` (`arXiv:2403.04291`): Section 4,
  Lemma 4.3 (`\label{hep}`, lines 703–708) and Theorem 4.4 (lines 710–718).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2403_04291

/-! ### 1. Biased Error Functions, Nonlinear Terms, and Discrete Error Equations -/

section ErrorDefs

variable (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ)

/-- Biased positive-ion error $e_p^k = p_h(t_k) - p_h^k$ for CNFDP2. -/
noncomputable def errH1P (k : ℕ) : GridFun N :=
  refP aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).p

/-- Biased predictor positive-ion error $\tilde{e}_p^k = p_h(t_k) - \tilde{p}_h^k$ for CNFDP2. -/
noncomputable def errH1PTilde (k : ℕ) : GridFun N :=
  refP aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).pTilde

/-- Biased negative-ion error $e_n^k = n_h(t_k) - n_h^k$ for CNFDP2. -/
noncomputable def errH1N (k : ℕ) : GridFun N :=
  refN aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).n

/-- Biased predictor negative-ion error $\tilde{e}_n^k = n_h(t_k) - \tilde{n}_h^k$ for CNFDP2. -/
noncomputable def errH1NTilde (k : ℕ) : GridFun N :=
  refN aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).nTilde

/-- Biased electric-potential error $e_\phi^k = \phi_h(t_k) - \phi_h^k$ for CNFDP2. -/
noncomputable def errH1Phi (k : ℕ) : GridFun N :=
  refPhi aₗ bₗ L N φ ((k : ℝ) * τ) -
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).phi

/-- Nonlinear positive-ion error term $T_1^k$ for CNFDP2. -/
noncomputable def nonlinH1T1 (k : ℕ) : GridFun N :=
  let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  divAvgGrad L N (extrapGrid (refP aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
      (refP aₗ bₗ L N p n ((k : ℝ) * τ)))
    (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ)) (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))) -
    divAvgGrad L N (extrapGrid (seq (k - 1)).p (seq k).p)
      (extrapGrid (seq (k - 1)).phi (seq k).phi)

/-- Nonlinear negative-ion error term $T_2^k$ for CNFDP2. -/
noncomputable def nonlinH1T2 (k : ℕ) : GridFun N :=
  let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  divAvgGrad L N (extrapGrid (seq (k - 1)).n (seq k).n)
      (extrapGrid (seq (k - 1)).phi (seq k).phi) -
    divAvgGrad L N (extrapGrid (refN aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
        (refN aₗ bₗ L N p n ((k : ℝ) * τ)))
      (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ))
        (refPhi aₗ bₗ L N φ ((k : ℝ) * τ)))

theorem errH1P_def (k : ℕ) : errH1P aₗ bₗ L N τ p n k = refP aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).p := by
  rw [errH1P]

theorem errH1PTilde_def (k : ℕ) : errH1PTilde aₗ bₗ L N τ p n k =
    refP aₗ bₗ L N p n ((k : ℝ) * τ) -
      (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).pTilde := by
  rw [errH1PTilde]

theorem errH1N_def (k : ℕ) : errH1N aₗ bₗ L N τ p n k = refN aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).n := by
  rw [errH1N]

theorem errH1NTilde_def (k : ℕ) : errH1NTilde aₗ bₗ L N τ p n k =
    refN aₗ bₗ L N p n ((k : ℝ) * τ) -
      (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).nTilde := by
  rw [errH1NTilde]

theorem errH1Phi_def (k : ℕ) : errH1Phi aₗ bₗ L N τ p n φ k =
    refPhi aₗ bₗ L N φ ((k : ℝ) * τ) -
      (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).phi := by
  rw [errH1Phi]

theorem nonlinH1T1_def (k : ℕ) : nonlinH1T1 aₗ bₗ L N τ p n φ k =
    let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
    divAvgGrad L N (extrapGrid (refP aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
        (refP aₗ bₗ L N p n ((k : ℝ) * τ)))
      (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ))
        (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))) -
      divAvgGrad L N (extrapGrid (seq (k - 1)).p (seq k).p)
        (extrapGrid (seq (k - 1)).phi (seq k).phi) := by
  rw [nonlinH1T1]

theorem nonlinH1T2_def (k : ℕ) : nonlinH1T2 aₗ bₗ L N τ p n φ k =
    let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
    divAvgGrad L N (extrapGrid (seq (k - 1)).n (seq k).n)
        (extrapGrid (seq (k - 1)).phi (seq k).phi) -
      divAvgGrad L N (extrapGrid (refN aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
          (refN aₗ bₗ L N p n ((k : ℝ) * τ)))
        (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ))
          (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))) := by
  rw [nonlinH1T2]

end ErrorDefs

section ErrorEquations

variable {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}

private lemma seq2_0_p_eq (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 0).p =
      refP aₗ bₗ L N p n 0 := by
  change (initMass aₗ bₗ L N (p 0) (n 0) / l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N)) •
      interpGrid aₗ bₗ L N (p 0) = (1 + epsP aₗ bₗ L N p n 0) • interpGrid aₗ bₗ L N (p 0)
  rw [one_add_epsP_eq hp0]

private lemma seq2_0_n_eq (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 0).n =
      refN aₗ bₗ L N p n 0 := by
  change (initMass aₗ bₗ L N (p 0) (n 0) / l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) •
      interpGrid aₗ bₗ L N (n 0) = (1 + epsN aₗ bₗ L N p n 0) • interpGrid aₗ bₗ L N (n 0)
  rw [one_add_epsN_eq hn0]

/-- Initial positive-ion error vanishes identically: $e_p^0 = 0$. -/
theorem errH1P_zero (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    errH1P aₗ bₗ L N τ p n 0 = 0 := by
  rw [errH1P_def, Nat.cast_zero, zero_mul, seq2_0_p_eq hp0, sub_self]

/-- Initial predictor positive-ion error vanishes identically: $\tilde{e}_p^0 = 0$. -/
theorem errH1PTilde_zero (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    errH1PTilde aₗ bₗ L N τ p n 0 = 0 := errH1P_zero hp0

/-- Initial negative-ion error vanishes identically: $e_n^0 = 0$. -/
theorem errH1N_zero (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    errH1N aₗ bₗ L N τ p n 0 = 0 := by
  rw [errH1N_def, Nat.cast_zero, zero_mul, seq2_0_n_eq hn0, sub_self]

/-- Initial predictor negative-ion error vanishes identically: $\tilde{e}_n^0 = 0$. -/
theorem errH1NTilde_zero (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    errH1NTilde aₗ bₗ L N τ p n 0 = 0 := errH1N_zero hn0

/-- Mean-zero property $\langle e_p^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errH1P_isMeanZero (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N)) (k : ℕ)
    (hpk : l2Inner L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errH1P aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errH1P_def, l2Inner_sub_left, refP_mass hpk,
    cnfdp2Seq_p_mass hL hp0 k]; exact sub_self _

/-- Mean-zero property $\langle \tilde{e}_p^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errH1PTilde_isMeanZero (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N)) (k : ℕ)
    (hpk : l2Inner L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errH1PTilde aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errH1PTilde_def, l2Inner_sub_left, refP_mass hpk,
    cnfdp2Seq_pTilde_mass hL hτ hp0 k]; exact sub_self _

/-- Mean-zero property $\langle e_n^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errH1N_isMeanZero (hL : 0 < L)
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ)
    (hnk : l2Inner L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errH1N aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errH1N_def, l2Inner_sub_left, refN_mass hnk,
    cnfdp2Seq_n_mass hL hn0 k]; exact sub_self _

/-- Mean-zero property $\langle \tilde{e}_n^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errH1NTilde_isMeanZero (hL : 0 < L) (hτ : 0 < τ)
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ)
    (hnk : l2Inner L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errH1NTilde aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errH1NTilde_def, l2Inner_sub_left, refN_mass hnk,
    cnfdp2Seq_nTilde_mass hL hτ hn0 k]; exact sub_self _

/-- Mean-zero property $e_\phi^k \in X_0$ for all $k \ge 0$. -/
theorem errH1Phi_isMeanZero (hL : 0 < L) (k : ℕ) : IsMeanZero (errH1Phi aₗ bₗ L N τ p n φ k) :=
  isMeanZero_sub (refPhi_isMeanZero hL φ _) (cnfdp2Seq_phi_isMeanZero L N τ _ _ k)

/-- Discrete Poisson error equation $-\Delta_h e_\phi^k = e_p^k - e_n^k + R_\phi^k$
for all $k \ge 0$. -/
theorem errH1_poisson_eq (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ) :
    -laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ k) = errH1P aₗ bₗ L N τ p n k -
      errH1N aₗ bₗ L N τ p n k + truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ) := by
  have hseq := cnfdp2Seq_poisson_eq (τ := τ) hL hp0 hn0 k
  have htr := truncPhi_def aₗ bₗ L N p n φ ((k : ℝ) * τ)
  rw [errH1Phi_def, laplacianH_sub, errH1P_def, errH1N_def, htr]
  ext q; have hq := congrFun hseq q
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply] at hq ⊢; linarith

/-- Discrete $H^2$ elliptic regularity for the CNFDP2 electric-potential error:
$\|\nabla_h^- e_\phi^k\|_{H^1} \le \sqrt{L^2 + 1} (\|e_p^k\| + \|e_n^k\| + \|R_\phi^k\|)$. -/
theorem errH1_phi_gradH1_bound (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ) :
    gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) ≤
      Real.sqrt (L ^ 2 + 1) * (l2Norm L N (errH1P aₗ bₗ L N τ p n k) +
        l2Norm L N (errH1N aₗ bₗ L N τ p n k) +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ))) := by
  refine (gradH1Norm_le_of_neg_laplacianH hL (errH1Phi_isMeanZero hL k)
    (errH1_poisson_eq (aₗ := aₗ) (bₗ := bₗ) (τ := τ) (p := p) (n := n) (φ := φ)
      hL hp0 hn0 k)).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  linarith [l2Norm_add_le L N (errH1P aₗ bₗ L N τ p n k - errH1N aₗ bₗ L N τ p n k)
      (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)),
    l2Norm_sub_le L N (errH1P aₗ bₗ L N τ p n k) (errH1N aₗ bₗ L N τ p n k)]

private lemma errH1_phi_grad_add_lap_bound (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ) :
    gradL2Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) +
        l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ k)) ≤
      (L + 1) * (l2Norm L N (errH1P aₗ bₗ L N τ p n k) +
        l2Norm L N (errH1N aₗ bₗ L N τ p n k) +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ))) := by
  have hpois := errH1_poisson_eq (aₗ := aₗ) (bₗ := bₗ) (τ := τ) (p := p) (n := n) (φ := φ)
    hL hp0 hn0 k
  have hgrad := gradL2Norm_le_of_neg_laplacianH hL (errH1Phi_isMeanZero hL k) hpois
  have hlap : l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ k)) =
      l2Norm L N (errH1P aₗ bₗ L N τ p n k - errH1N aₗ bₗ L N τ p n k +
        truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) := by
    rw [← l2Norm_neg L N, hpois]
  have htri : l2Norm L N (errH1P aₗ bₗ L N τ p n k - errH1N aₗ bₗ L N τ p n k +
      truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) ≤
      l2Norm L N (errH1P aₗ bₗ L N τ p n k) + l2Norm L N (errH1N aₗ bₗ L N τ p n k) +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) := by
    linarith [l2Norm_add_le L N (errH1P aₗ bₗ L N τ p n k - errH1N aₗ bₗ L N τ p n k)
        (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)),
      l2Norm_sub_le L N (errH1P aₗ bₗ L N τ p n k) (errH1N aₗ bₗ L N τ p n k)]
  nlinarith [mul_le_mul_of_nonneg_left htri hL.le]

private lemma errH1_step0_signed_eq {σ : ℝ} {r1 r0 s1 phiR phiS : GridFun N}
    (hstep : τ⁻¹ • (s1 - r0) = laplacianH L N s1 + σ • divAvgGrad L N r0 phiS) :
    τ⁻¹ • ((r1 - s1) - (r0 - r0)) = laplacianH L N (r1 - s1) +
      σ • divAvgGrad L N r0 (phiR - phiS) +
      (τ⁻¹ • (r1 - r0) - laplacianH L N r1 - σ • divAvgGrad L N r0 phiR) := by
  rw [laplacianH_sub, divAvgGrad_sub_right]; ext q; have hq := congrFun hstep q
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hq ⊢; linarith

/-- First-step positive-ion error equation ($k = 0 \to 1$) for CNFDP2. -/
theorem errH1_step0_p_eq (hτ : 0 < τ)
    (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    τ⁻¹ • (errH1PTilde aₗ bₗ L N τ p n 1 - errH1P aₗ bₗ L N τ p n 0) =
      laplacianH L N (errH1PTilde aₗ bₗ L N τ p n 1) +
        divAvgGrad L N (refP aₗ bₗ L N p n 0) (errH1Phi aₗ bₗ L N τ p n φ 0) +
        truncP0 aₗ bₗ L N τ p n φ := by
  have hstep := cnfdp2Seq_step0_p_eq L N hτ
    (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  rw [seq2_0_p_eq hp0, ← one_smul ℝ (divAvgGrad L N _ _)] at hstep
  rw [errH1PTilde_def, errH1P_def, errH1Phi_def, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
    seq2_0_p_eq hp0]
  have h := errH1_step0_signed_eq (σ := 1) (r1 := refP aₗ bₗ L N p n τ)
    (phiR := refPhi aₗ bₗ L N φ 0) hstep
  simp only [one_smul] at h; exact h

/-- First-step negative-ion error equation ($k = 0 \to 1$) for CNFDP2. -/
theorem errH1_step0_n_eq (hτ : 0 < τ)
    (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    τ⁻¹ • (errH1NTilde aₗ bₗ L N τ p n 1 - errH1N aₗ bₗ L N τ p n 0) =
      laplacianH L N (errH1NTilde aₗ bₗ L N τ p n 1) -
        divAvgGrad L N (refN aₗ bₗ L N p n 0) (errH1Phi aₗ bₗ L N τ p n φ 0) +
        truncN0 aₗ bₗ L N τ p n φ := by
  have hstep := cnfdp2Seq_step0_n_eq L N hτ
    (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  rw [seq2_0_n_eq hn0] at hstep
  have hstep' : τ⁻¹ • ((cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
      1).nTilde - refN aₗ bₗ L N p n 0) = laplacianH L N (cnfdp2Seq L N τ
      (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 1).nTilde +
      (-1 : ℝ) • divAvgGrad L N (refN aₗ bₗ L N p n 0)
        (cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 0).phi := by
    rw [hstep, neg_one_smul, sub_eq_add_neg]
  rw [errH1NTilde_def, errH1N_def, errH1Phi_def, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
    seq2_0_n_eq hn0]
  have h := errH1_step0_signed_eq (σ := -1) (r1 := refN aₗ bₗ L N p n τ)
    (phiR := refPhi aₗ bₗ L N φ 0) hstep'
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h; exact h

private lemma errH1_step_signed_eq {σ : ℝ} {rN rC sN sC dR dS : GridFun N}
    (hstep : τ⁻¹ • (sN - sC) = (1 / 2 : ℝ) • laplacianH L N (sN + sC) + σ • dS) :
    τ⁻¹ • ((rN - sN) - (rC - sC)) = (1 / 2 : ℝ) • laplacianH L N ((rN - sN) + (rC - sC)) +
      σ • (dR - dS) + (τ⁻¹ • (rN - rC) - (1 / 2 : ℝ) • laplacianH L N (rN + rC) - σ • dR) := by
  have hlap : laplacianH L N ((rN - sN) + (rC - sC)) =
      laplacianH L N (rN + rC) - laplacianH L N (sN + sC) := by
    rw [← laplacianH_sub]; congr 1; ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hlap]; ext q; have hq := congrFun hstep q
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hq ⊢; linarith

/-- General-step positive-ion error equation ($k \ge 1$) for CNFDP2. -/
theorem errH1_step_p_eq (hτ : 0 < τ) {k : ℕ} (hk : 1 ≤ k) :
    τ⁻¹ • (errH1PTilde aₗ bₗ L N τ p n (k + 1) - errH1P aₗ bₗ L N τ p n k) =
      (1 / 2 : ℝ) • laplacianH L N
          (errH1PTilde aₗ bₗ L N τ p n (k + 1) + errH1P aₗ bₗ L N τ p n k) +
        nonlinH1T1 aₗ bₗ L N τ p n φ k + truncP aₗ bₗ L N τ p n φ k := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  have hstep :=
    cnfdp2Seq_step_p_eq L N hτ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) m
  rw [← one_smul ℝ (divAvgGrad L N _ _)] at hstep
  have h := errH1_step_signed_eq (σ := 1)
    (rN := refP aₗ bₗ L N p n (((m + 2 : ℕ) : ℝ) * τ))
    (rC := refP aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ))
    (dR := divAvgGrad L N (extrapGrid (refP aₗ bₗ L N p n ((m : ℝ) * τ))
        (refP aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ)))
      (extrapGrid (refPhi aₗ bₗ L N φ ((m : ℝ) * τ))
        (refPhi aₗ bₗ L N φ (((m + 1 : ℕ) : ℝ) * τ)))) hstep
  simp only [one_smul] at h; exact h

/-- General-step negative-ion error equation ($k \ge 1$) for CNFDP2. -/
theorem errH1_step_n_eq (hτ : 0 < τ) {k : ℕ} (hk : 1 ≤ k) :
    τ⁻¹ • (errH1NTilde aₗ bₗ L N τ p n (k + 1) - errH1N aₗ bₗ L N τ p n k) =
      (1 / 2 : ℝ) • laplacianH L N
          (errH1NTilde aₗ bₗ L N τ p n (k + 1) + errH1N aₗ bₗ L N τ p n k) +
        nonlinH1T2 aₗ bₗ L N τ p n φ k + truncN aₗ bₗ L N τ p n φ k := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  have hstep :=
    cnfdp2Seq_step_n_eq L N hτ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) m
  set seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  have hstep' : τ⁻¹ • ((seq (m + 2)).nTilde - (seq (m + 1)).n) =
      (1 / 2 : ℝ) • laplacianH L N ((seq (m + 2)).nTilde + (seq (m + 1)).n) +
        (-1 : ℝ) • divAvgGrad L N (extrapGrid (seq m).n (seq (m + 1)).n)
          (extrapGrid (seq m).phi (seq (m + 1)).phi) := by
    rw [hstep, neg_one_smul, sub_eq_add_neg]; rfl
  have h := errH1_step_signed_eq (σ := -1)
    (rN := refN aₗ bₗ L N p n (((m + 2 : ℕ) : ℝ) * τ))
    (rC := refN aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ))
    (dR := divAvgGrad L N (extrapGrid (refN aₗ bₗ L N p n ((m : ℝ) * τ))
        (refN aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ)))
      (extrapGrid (refPhi aₗ bₗ L N φ ((m : ℝ) * τ))
        (refPhi aₗ bₗ L N φ (((m + 1 : ℕ) : ℝ) * τ)))) hstep'
  simp only [neg_one_smul, neg_sub, sub_neg_eq_add] at h; exact h

end ErrorEquations

/-! ### 2. Lemma 4.3: Discrete $H^1$ Projection Error Contraction -/

section Lemma43

/-- **Section 4 Lemma 4.3**: Discrete $H^1$ projection error contraction for all
$k \ge 0$: $\|e_p^k\|_{H^1}^2 + \|e_p^k - \tilde{e}_p^k\|_{H^1}^2 \le \|\tilde{e}_p^k\|_{H^1}^2$
and $\|e_n^k\|_{H^1}^2 + \|e_n^k - \tilde{e}_n^k\|_{H^1}^2 \le \|\tilde{e}_n^k\|_{H^1}^2$. -/
theorem lemma_h1_projection_error_contraction {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ}
    {p n : ℝ → ℝ × ℝ → ℝ} (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ)
    (hpref : refP aₗ bₗ L N p n ((k : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (hnref : refN aₗ bₗ L N p n ((k : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0))) :
    (h1Norm L N (errH1P aₗ bₗ L N τ p n k) ^ 2 +
        h1Norm L N (errH1P aₗ bₗ L N τ p n k - errH1PTilde aₗ bₗ L N τ p n k) ^ 2 ≤
      h1Norm L N (errH1PTilde aₗ bₗ L N τ p n k) ^ 2) ∧
    (h1Norm L N (errH1N aₗ bₗ L N τ p n k) ^ 2 +
        h1Norm L N (errH1N aₗ bₗ L N τ p n k - errH1NTilde aₗ bₗ L N τ p n k) ^ 2 ≤
      h1Norm L N (errH1NTilde aₗ bₗ L N τ p n k) ^ 2) := by
  rcases k with _ | m
  · rw [errH1P_zero hp0.ne', errH1PTilde_zero hp0.ne', errH1N_zero hn0.ne',
      errH1NTilde_zero hn0.ne']; simp
  · have hM := cnfdp2InitMass_pos (n0 := interpGrid aₗ bₗ L N (n 0)) hp0
    exact ⟨by rw [errH1P_def, errH1PTilde_def, cnfdp2Seq_succ_p]
              exact h1Proj_error_contraction hL hM _ hpref,
           by rw [errH1N_def, errH1NTilde_def, cnfdp2Seq_succ_n]
              exact h1Proj_error_contraction hL hM _ hnref⟩

end Lemma43

/-! ### 3. Discrete Product Rule and $L^2$ Nonlinear Estimates for `divAvgGrad` -/

section NonlinearH1

variable {L : ℝ} {N : ℕ} [NeZero N]

/-- Pointwise discrete product rule in the $x$-direction for `divAvgGrad`:
$D_x^+ ((\mathcal{A}_x w) D_x^- u)_p = (\mathcal{A}_x w)_{p + e_x} D_x^+ D_x^- u_p +
\tfrac{1}{2}(D_x^+ w_p + D_x^- w_p) D_x^- u_p$. -/
theorem diffFwdX_avgX_mul_diffBwdX (w u : GridFun N) (p : ZMod N × ZMod N) :
    diffFwdX L N (fun q ↦ avgX w q * diffBwdX L N u q) p =
      avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N u) p +
        (1 / 2 : ℝ) * (diffFwdX L N w p + diffBwdX L N w p) * diffBwdX L N u p := by
  rcases p with ⟨j, i⟩
  simp only [diffFwdX_apply, diffBwdX_apply, avgX_apply, add_sub_cancel_right]
  ring

/-- Pointwise discrete product rule in the $y$-direction for `divAvgGrad`:
$D_y^+ ((\mathcal{A}_y w) D_y^- u)_p = (\mathcal{A}_y w)_{p + e_y} D_y^+ D_y^- u_p +
\tfrac{1}{2}(D_y^+ w_p + D_y^- w_p) D_y^- u_p$. -/
theorem diffFwdY_avgY_mul_diffBwdY (w u : GridFun N) (p : ZMod N × ZMod N) :
    diffFwdY L N (fun q ↦ avgY w q * diffBwdY L N u q) p =
      avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N u) p +
        (1 / 2 : ℝ) * (diffFwdY L N w p + diffBwdY L N w p) * diffBwdY L N u p := by
  rcases p with ⟨j, i⟩
  simp only [diffFwdY_apply, diffBwdY_apply, avgY_apply, add_sub_cancel_right]
  ring

private lemma l2Norm_mul_le_of_bound (a b : GridFun N) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ q, |a q| ≤ M) :
    l2Norm L N (fun q ↦ a q * b q) ≤ M * l2Norm L N b := by
  have hsq : l2Norm L N (fun q ↦ a q * b q) ^ 2 ≤ (M * l2Norm L N b) ^ 2 := by
    rw [l2Norm_sq, mul_pow, l2Norm_sq, l2Inner_def, l2Inner_def, dotProduct, dotProduct,
      ← mul_assoc, mul_comm (M ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left (by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
      have hqa : a q ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (a q)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha q) 2
      nlinarith [mul_self_nonneg (b q)]) (sq_nonneg _)
  nlinarith [l2Norm_nonneg L N (fun q ↦ a q * b q), mul_nonneg hM (l2Norm_nonneg L N b)]

private lemma l2Norm_mul_comm (a b : GridFun N) :
    l2Norm L N (fun q ↦ a q * b q) = l2Norm L N (fun q ↦ b q * a q) := by
  congr 1; ext q; exact mul_comm _ _

private lemma l2Norm_shift_perm (u : GridFun N) (e : Equiv.Perm (ZMod N × ZMod N)) :
    l2Norm L N (fun q ↦ u (e q)) = l2Norm L N u := by
  rw [l2Norm_def, l2Norm_def, l2Inner_def, l2Inner_def]; congr 2
  exact Equiv.sum_comp e (fun q ↦ u q * u q)

private lemma l2Norm_diffBwdX_le_gradL2Norm (u : GridFun N) :
    l2Norm L N (diffBwdX L N u) ≤ gradL2Norm L N u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (l2Inner_self_nonneg L N (diffBwdY L N u)))

private lemma l2Norm_diffBwdY_le_gradL2Norm (u : GridFun N) :
    l2Norm L N (diffBwdY L N u) ≤ gradL2Norm L N u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (l2Inner_self_nonneg L N (diffBwdX L N u)))

private lemma abs_diffFwdX_le_gradLInfNorm (w : GridFun N) (p : ZMod N × ZMod N) :
    |diffFwdX L N w p| ≤ gradLInfNorm L N w := by
  have h : diffFwdX L N w p = diffBwdX L N w (p.1, p.2 + 1) := by
    rcases p with ⟨j, i⟩; simp [diffFwdX_apply, diffBwdX_apply]
  rw [h]; exact abs_diffBwdX_le_gradLInfNorm L N w _

private lemma abs_diffFwdY_le_gradLInfNorm (w : GridFun N) (p : ZMod N × ZMod N) :
    |diffFwdY L N w p| ≤ gradLInfNorm L N w := by
  have h : diffFwdY L N w p = diffBwdY L N w (p.1 + 1, p.2) := by
    rcases p with ⟨j, i⟩; simp [diffFwdY_apply, diffBwdY_apply]
  rw [h]; exact abs_diffBwdY_le_gradLInfNorm L N w _

/-- Discrete $L^2$ bound on `divAvgGrad L N w v` using $W^{1,\infty}$ on `w` and $H^2$ on `v`. -/
theorem divAvgGrad_l2Norm_le_w1Inf_h2 (w v : GridFun N) :
    l2Norm L N (divAvgGrad L N w v) ≤
      2 * (lInfNorm N w + gradLInfNorm L N w) *
        (gradL2Norm L N v + l2Norm L N (laplacianH L N v)) := by
  have hsplit : divAvgGrad L N w v =
      ((fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p) +
        (fun p ↦ ((1 / 2 : ℝ) * (diffFwdX L N w p + diffBwdX L N w p)) * diffBwdX L N v p)) +
      ((fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p) +
        (fun p ↦ ((1 / 2 : ℝ) * (diffFwdY L N w p + diffBwdY L N w p)) * diffBwdY L N v p)) := by
    ext p; simp only [divAvgGrad_def, Pi.add_apply, diffFwdX_avgX_mul_diffBwdX,
      diffFwdY_avgY_mul_diffBwdY]
  rw [hsplit]
  have hx1 : l2Norm L N (fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p) ≤
      lInfNorm N w * l2Norm L N (laplacianH L N v) :=
    (l2Norm_mul_le_of_bound _ _ (lInfNorm_nonneg N w) fun p ↦
      (abs_apply_le_lInfNorm N (avgX w) _).trans (lInfNorm_avgX_le N w)).trans
      (mul_le_mul_of_nonneg_left (l2Norm_diffFwdX_diffBwdX_le_laplacianH L N v)
        (lInfNorm_nonneg N w))
  have hy1 : l2Norm L N (fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p) ≤
      lInfNorm N w * l2Norm L N (laplacianH L N v) :=
    (l2Norm_mul_le_of_bound _ _ (lInfNorm_nonneg N w) fun p ↦
      (abs_apply_le_lInfNorm N (avgY w) _).trans (lInfNorm_avgY_le N w)).trans
      (mul_le_mul_of_nonneg_left (l2Norm_diffFwdY_diffBwdY_le_laplacianH L N v)
        (lInfNorm_nonneg N w))
  have hx2 : l2Norm L N (fun p ↦ ((1 / 2 : ℝ) * (diffFwdX L N w p + diffBwdX L N w p)) *
      diffBwdX L N v p) ≤ gradLInfNorm L N w * gradL2Norm L N v :=
    (l2Norm_mul_le_of_bound _ _ (gradLInfNorm_nonneg L N w) fun p ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le (diffFwdX L N w p) (diffBwdX L N w p),
        abs_diffFwdX_le_gradLInfNorm (L := L) w p,
        abs_diffBwdX_le_gradLInfNorm L N w p]).trans
      (mul_le_mul_of_nonneg_left (l2Norm_diffBwdX_le_gradL2Norm v) (gradLInfNorm_nonneg L N w))
  have hy2 : l2Norm L N (fun p ↦ ((1 / 2 : ℝ) * (diffFwdY L N w p + diffBwdY L N w p)) *
      diffBwdY L N v p) ≤ gradLInfNorm L N w * gradL2Norm L N v :=
    (l2Norm_mul_le_of_bound _ _ (gradLInfNorm_nonneg L N w) fun p ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le (diffFwdY L N w p) (diffBwdY L N w p),
        abs_diffFwdY_le_gradLInfNorm (L := L) w p,
        abs_diffBwdY_le_gradLInfNorm L N w p]).trans
      (mul_le_mul_of_nonneg_left (l2Norm_diffBwdY_le_gradL2Norm v) (gradLInfNorm_nonneg L N w))
  have htri1 := l2Norm_add_le L N
    ((fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p) +
      (fun p ↦ ((1 / 2 : ℝ) * (diffFwdX L N w p + diffBwdX L N w p)) * diffBwdX L N v p))
    ((fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p) +
      (fun p ↦ ((1 / 2 : ℝ) * (diffFwdY L N w p + diffBwdY L N w p)) * diffBwdY L N v p))
  have htri2 := l2Norm_add_le L N
    (fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p)
    (fun p ↦ ((1 / 2 : ℝ) * (diffFwdX L N w p + diffBwdX L N w p)) * diffBwdX L N v p)
  have htri3 := l2Norm_add_le L N
    (fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p)
    (fun p ↦ ((1 / 2 : ℝ) * (diffFwdY L N w p + diffBwdY L N w p)) * diffBwdY L N v p)
  nlinarith [lInfNorm_nonneg N w, gradLInfNorm_nonneg L N w,
    gradL2Norm_nonneg L N v, l2Norm_nonneg L N (laplacianH L N v)]

/-- Discrete $L^2$ bound on `divAvgGrad L N w v` using $H^1$ on `w` and $W^{2,\infty}$ on `v`. -/
theorem divAvgGrad_l2Norm_le_h1_w2Inf (w v : GridFun N) :
    l2Norm L N (divAvgGrad L N w v) ≤
      2 * h1Norm L N w * (gradLInfNorm L N v +
        lInfNorm N (diffFwdX L N (diffBwdX L N v)) +
        lInfNorm N (diffFwdY L N (diffBwdY L N v))) := by
  have hsplit : divAvgGrad L N w v =
      ((fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p) +
        (fun p ↦ ((1 / 2 : ℝ) • (diffFwdX L N w + diffBwdX L N w)) p * diffBwdX L N v p)) +
      ((fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p) +
        (fun p ↦ ((1 / 2 : ℝ) • (diffFwdY L N w + diffBwdY L N w)) p * diffBwdY L N v p)) := by
    ext p; simp only [divAvgGrad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      diffFwdX_avgX_mul_diffBwdX, diffFwdY_avgY_mul_diffBwdY]
  rw [hsplit]
  have havgX : l2Norm L N (fun p ↦ avgX w (p.1, p.2 + 1)) ≤ h1Norm L N w := by
    have hs := l2Norm_shift_perm (L := L) (avgX w)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))
    change l2Norm L N (fun p ↦ avgX w (p.1, p.2 + 1)) = l2Norm L N (avgX w) at hs
    rw [hs]; exact (l2Norm_avgX_le L N w).trans (l2Norm_le_h1Norm L N w)
  have havgY : l2Norm L N (fun p ↦ avgY w (p.1 + 1, p.2)) ≤ h1Norm L N w := by
    have hs := l2Norm_shift_perm (L := L) (avgY w)
      (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))
    change l2Norm L N (fun p ↦ avgY w (p.1 + 1, p.2)) = l2Norm L N (avgY w) at hs
    rw [hs]; exact (l2Norm_avgY_le L N w).trans (l2Norm_le_h1Norm L N w)
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have hdx : l2Norm L N ((1 / 2 : ℝ) • (diffFwdX L N w + diffBwdX L N w)) ≤ h1Norm L N w := by
    rw [l2Norm_smul, h12]
    have h1 := l2Norm_add_le L N (diffFwdX L N w) (diffBwdX L N w)
    rw [l2Norm_diffFwdX_eq_diffBwdX] at h1
    linarith [l2Norm_diffBwdX_le_gradL2Norm (L := L) w, gradL2Norm_le_h1Norm L N w]
  have hdy : l2Norm L N ((1 / 2 : ℝ) • (diffFwdY L N w + diffBwdY L N w)) ≤ h1Norm L N w := by
    rw [l2Norm_smul, h12]
    have h1 := l2Norm_add_le L N (diffFwdY L N w) (diffBwdY L N w)
    rw [l2Norm_diffFwdY_eq_diffBwdY] at h1
    linarith [l2Norm_diffBwdY_le_gradL2Norm (L := L) w, gradL2Norm_le_h1Norm L N w]
  have hx1 : l2Norm L N (fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p) ≤
      lInfNorm N (diffFwdX L N (diffBwdX L N v)) * h1Norm L N w := by
    rw [l2Norm_mul_comm]
    exact (l2Norm_mul_le_of_bound _ _ (lInfNorm_nonneg N _) (abs_apply_le_lInfNorm N _)).trans
      (mul_le_mul_of_nonneg_left havgX (lInfNorm_nonneg N _))
  have hy1 : l2Norm L N (fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p) ≤
      lInfNorm N (diffFwdY L N (diffBwdY L N v)) * h1Norm L N w := by
    rw [l2Norm_mul_comm]
    exact (l2Norm_mul_le_of_bound _ _ (lInfNorm_nonneg N _) (abs_apply_le_lInfNorm N _)).trans
      (mul_le_mul_of_nonneg_left havgY (lInfNorm_nonneg N _))
  have hx2 : l2Norm L N (fun p ↦ ((1 / 2 : ℝ) • (diffFwdX L N w + diffBwdX L N w)) p *
      diffBwdX L N v p) ≤ gradLInfNorm L N v * h1Norm L N w := by
    rw [l2Norm_mul_comm]
    exact (l2Norm_mul_le_of_bound _ _ (gradLInfNorm_nonneg L N v)
      (abs_diffBwdX_le_gradLInfNorm L N v)).trans
      (mul_le_mul_of_nonneg_left hdx (gradLInfNorm_nonneg L N v))
  have hy2 : l2Norm L N (fun p ↦ ((1 / 2 : ℝ) • (diffFwdY L N w + diffBwdY L N w)) p *
      diffBwdY L N v p) ≤ gradLInfNorm L N v * h1Norm L N w := by
    rw [l2Norm_mul_comm]
    exact (l2Norm_mul_le_of_bound _ _ (gradLInfNorm_nonneg L N v)
      (abs_diffBwdY_le_gradLInfNorm L N v)).trans
      (mul_le_mul_of_nonneg_left hdy (gradLInfNorm_nonneg L N v))
  have htri1 := l2Norm_add_le L N
    ((fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p) +
      (fun p ↦ ((1 / 2 : ℝ) • (diffFwdX L N w + diffBwdX L N w)) p * diffBwdX L N v p))
    ((fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p) +
      (fun p ↦ ((1 / 2 : ℝ) • (diffFwdY L N w + diffBwdY L N w)) p * diffBwdY L N v p))
  have htri2 := l2Norm_add_le L N
    (fun p ↦ avgX w (p.1, p.2 + 1) * diffFwdX L N (diffBwdX L N v) p)
    (fun p ↦ ((1 / 2 : ℝ) • (diffFwdX L N w + diffBwdX L N w)) p * diffBwdX L N v p)
  have htri3 := l2Norm_add_le L N
    (fun p ↦ avgY w (p.1 + 1, p.2) * diffFwdY L N (diffBwdY L N v) p)
    (fun p ↦ ((1 / 2 : ℝ) • (diffFwdY L N w + diffBwdY L N w)) p * diffBwdY L N v p)
  nlinarith [h1Norm_nonneg L N w, gradLInfNorm_nonneg L N v,
    lInfNorm_nonneg N (diffFwdX L N (diffBwdX L N v)),
    lInfNorm_nonneg N (diffFwdY L N (diffBwdY L N v))]

private lemma l2Norm_divAvgGrad_diff_le {B₂ : ℝ} (hB₂ : 0 < B₂)
    (w₁ w₂ v₁ v₂ W₁ W₂ V₁ V₂ : GridFun N)
    (hW₁ : lInfNorm N W₁ + gradLInfNorm L N W₁ ≤ B₂ + 1)
    (hW₂ : lInfNorm N W₂ + gradLInfNorm L N W₂ ≤ B₂ + 1)
    (hv₁ : gradLInfNorm L N v₁ + lInfNorm N (diffFwdX L N (diffBwdX L N v₁)) +
      lInfNorm N (diffFwdY L N (diffBwdY L N v₁)) ≤ B₂)
    (hv₂ : gradLInfNorm L N v₂ + lInfNorm N (diffFwdX L N (diffBwdX L N v₂)) +
      lInfNorm N (diffFwdY L N (diffBwdY L N v₂)) ≤ B₂) :
    l2Norm L N (divAvgGrad L N (extrapGrid w₁ w₂) (extrapGrid v₁ v₂) -
        divAvgGrad L N (extrapGrid W₁ W₂) (extrapGrid V₁ V₂)) ≤
      8 * B₂ * (h1Norm L N (w₂ - W₂) + h1Norm L N (w₁ - W₁)) +
      8 * (B₂ + 1) * (gradL2Norm L N (v₂ - V₂) + l2Norm L N (laplacianH L N (v₂ - V₂)) +
        gradL2Norm L N (v₁ - V₁) + l2Norm L N (laplacianH L N (v₁ - V₁))) := by
  have hext : ∀ u₁ u₂ : GridFun N, extrapGrid u₁ u₂ = (3 / 2 : ℝ) • u₂ - (1 / 2 : ℝ) • u₁ :=
    fun _ _ ↦ rfl
  have hsub : ∀ a₁ a₂ b₁ b₂ : GridFun N,
      extrapGrid a₁ a₂ - extrapGrid b₁ b₂ = extrapGrid (a₁ - b₁) (a₂ - b₂) := fun _ _ _ _ ↦ by
    rw [hext, hext, hext]; ext q; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [show divAvgGrad L N (extrapGrid w₁ w₂) (extrapGrid v₁ v₂) -
      divAvgGrad L N (extrapGrid W₁ W₂) (extrapGrid V₁ V₂) =
      divAvgGrad L N (extrapGrid (w₁ - W₁) (w₂ - W₂)) (extrapGrid v₁ v₂) +
      divAvgGrad L N (extrapGrid W₁ W₂) (extrapGrid (v₁ - V₁) (v₂ - V₂)) by
    rw [← hsub, ← hsub, divAvgGrad_sub_left, divAvgGrad_sub_right]
    ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring]
  have h32 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have hh1_ext : h1Norm L N (extrapGrid (w₁ - W₁) (w₂ - W₂)) ≤
      2 * (h1Norm L N (w₂ - W₂) + h1Norm L N (w₁ - W₁)) := by
    rw [hext]; refine (h1Norm_sub_le L N _ _).trans ?_; rw [h1Norm_smul, h1Norm_smul, h32, h12]
    linarith [h1Norm_nonneg L N (w₂ - W₂), h1Norm_nonneg L N (w₁ - W₁)]
  have hv_w2 : gradLInfNorm L N (extrapGrid v₁ v₂) +
      lInfNorm N (diffFwdX L N (diffBwdX L N (extrapGrid v₁ v₂))) +
      lInfNorm N (diffFwdY L N (diffBwdY L N (extrapGrid v₁ v₂))) ≤ 2 * B₂ := by
    have hg : gradLInfNorm L N (extrapGrid v₁ v₂) ≤
        (3 / 2) * gradLInfNorm L N v₂ + (1 / 2) * gradLInfNorm L N v₁ := by
      rw [hext, sub_eq_add_neg]; refine (gradLInfNorm_add_le L N _ _).trans ?_
      rw [gradLInfNorm_neg, gradLInfNorm_smul, gradLInfNorm_smul, h32, h12]
    have hxx : lInfNorm N (diffFwdX L N (diffBwdX L N (extrapGrid v₁ v₂))) ≤
        (3 / 2) * lInfNorm N (diffFwdX L N (diffBwdX L N v₂)) +
        (1 / 2) * lInfNorm N (diffFwdX L N (diffBwdX L N v₁)) := by
      rw [hext, diffBwdX_sub, diffFwdX_sub, diffBwdX_smul, diffFwdX_smul, diffBwdX_smul,
        diffFwdX_smul]
      refine (lInfNorm_sub_le N _ _).trans ?_; rw [lInfNorm_smul, lInfNorm_smul, h32, h12]
    have hyy : lInfNorm N (diffFwdY L N (diffBwdY L N (extrapGrid v₁ v₂))) ≤
        (3 / 2) * lInfNorm N (diffFwdY L N (diffBwdY L N v₂)) +
        (1 / 2) * lInfNorm N (diffFwdY L N (diffBwdY L N v₁)) := by
      rw [hext, diffBwdY_sub, diffFwdY_sub, diffBwdY_smul, diffFwdY_smul, diffBwdY_smul,
        diffFwdY_smul]
      refine (lInfNorm_sub_le N _ _).trans ?_; rw [lInfNorm_smul, lInfNorm_smul, h32, h12]
    linarith
  have hW_w1 : lInfNorm N (extrapGrid W₁ W₂) + gradLInfNorm L N (extrapGrid W₁ W₂) ≤
      2 * (B₂ + 1) := by
    have h1 : lInfNorm N (extrapGrid W₁ W₂) ≤
        (3 / 2) * lInfNorm N W₂ + (1 / 2) * lInfNorm N W₁ := by
      rw [hext]; refine (lInfNorm_sub_le N _ _).trans ?_
      rw [lInfNorm_smul, lInfNorm_smul, h32, h12]
    have h2 : gradLInfNorm L N (extrapGrid W₁ W₂) ≤
        (3 / 2) * gradLInfNorm L N W₂ + (1 / 2) * gradLInfNorm L N W₁ := by
      rw [hext, sub_eq_add_neg]; refine (gradLInfNorm_add_le L N _ _).trans ?_
      rw [gradLInfNorm_neg, gradLInfNorm_smul, gradLInfNorm_smul, h32, h12]
    linarith
  have hv_h2 : gradL2Norm L N (extrapGrid (v₁ - V₁) (v₂ - V₂)) +
      l2Norm L N (laplacianH L N (extrapGrid (v₁ - V₁) (v₂ - V₂))) ≤
      2 * (gradL2Norm L N (v₂ - V₂) + l2Norm L N (laplacianH L N (v₂ - V₂)) +
        gradL2Norm L N (v₁ - V₁) + l2Norm L N (laplacianH L N (v₁ - V₁))) := by
    have h1 : gradL2Norm L N (extrapGrid (v₁ - V₁) (v₂ - V₂)) ≤
        (3 / 2) * gradL2Norm L N (v₂ - V₂) + (1 / 2) * gradL2Norm L N (v₁ - V₁) := by
      rw [hext]; refine (gradL2Norm_sub_le L N _ _).trans ?_
      rw [gradL2Norm_smul, gradL2Norm_smul, h32, h12]
    have h2 : l2Norm L N (laplacianH L N (extrapGrid (v₁ - V₁) (v₂ - V₂))) ≤
        (3 / 2) * l2Norm L N (laplacianH L N (v₂ - V₂)) +
        (1 / 2) * l2Norm L N (laplacianH L N (v₁ - V₁)) := by
      rw [hext, laplacianH_sub, laplacianH_smul, laplacianH_smul]
      refine (l2Norm_sub_le L N _ _).trans ?_; rw [l2Norm_smul, l2Norm_smul, h32, h12]
    linarith [gradL2Norm_nonneg L N (v₂ - V₂), gradL2Norm_nonneg L N (v₁ - V₁),
      l2Norm_nonneg L N (laplacianH L N (v₂ - V₂)), l2Norm_nonneg L N (laplacianH L N (v₁ - V₁))]
  have hb1 : l2Norm L N (divAvgGrad L N (extrapGrid (w₁ - W₁) (w₂ - W₂)) (extrapGrid v₁ v₂)) ≤
      8 * B₂ * (h1Norm L N (w₂ - W₂) + h1Norm L N (w₁ - W₁)) := by
    have hnn1 : 0 ≤ gradLInfNorm L N (extrapGrid v₁ v₂) +
        lInfNorm N (diffFwdX L N (diffBwdX L N (extrapGrid v₁ v₂))) +
        lInfNorm N (diffFwdY L N (diffBwdY L N (extrapGrid v₁ v₂))) :=
      add_nonneg (add_nonneg (gradLInfNorm_nonneg L N _) (lInfNorm_nonneg N _))
        (lInfNorm_nonneg N _)
    have hnn2 : 0 ≤ 2 * (2 * (h1Norm L N (w₂ - W₂) + h1Norm L N (w₁ - W₁))) := by
      linarith [h1Norm_nonneg L N (w₂ - W₂), h1Norm_nonneg L N (w₁ - W₁)]
    exact (divAvgGrad_l2Norm_le_h1_w2Inf (L := L)
      (extrapGrid (w₁ - W₁) (w₂ - W₂)) (extrapGrid v₁ v₂)).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hh1_ext zero_le_two) hv_w2 hnn1 hnn2).trans_eq
        (by ring)
  have hb2 : l2Norm L N (divAvgGrad L N (extrapGrid W₁ W₂) (extrapGrid (v₁ - V₁) (v₂ - V₂))) ≤
      8 * (B₂ + 1) * (gradL2Norm L N (v₂ - V₂) + l2Norm L N (laplacianH L N (v₂ - V₂)) +
        gradL2Norm L N (v₁ - V₁) + l2Norm L N (laplacianH L N (v₁ - V₁))) := by
    have hnn1 : 0 ≤ gradL2Norm L N (extrapGrid (v₁ - V₁) (v₂ - V₂)) +
        l2Norm L N (laplacianH L N (extrapGrid (v₁ - V₁) (v₂ - V₂))) :=
      add_nonneg (gradL2Norm_nonneg L N _) (l2Norm_nonneg L N _)
    exact (divAvgGrad_l2Norm_le_w1Inf_h2 (L := L)
      (extrapGrid W₁ W₂) (extrapGrid (v₁ - V₁) (v₂ - V₂))).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hW_w1 zero_le_two) hv_h2 hnn1
        (by positivity)).trans_eq (by ring)
  exact (l2Norm_add_le L N _ _).trans (add_le_add hb1 hb2)

/-- Discrete $L^2$ nonlinear error estimates for CNFDP2 under the reference $W^{2,\infty}$ bound
and the numerical $W^{1,\infty}$ induction bound at time levels $m = k - 1, k$. -/
theorem lemma_nonlin_h1_bound {aₗ bₗ τ B₂ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hB₂ : 0 < B₂)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ)
    (href : ∀ m, (m = k - 1 ∨ m = k) →
      lInfNorm N (refP aₗ bₗ L N p n ((m : ℝ) * τ)) +
        gradLInfNorm L N (refP aₗ bₗ L N p n ((m : ℝ) * τ)) +
        lInfNorm N (refN aₗ bₗ L N p n ((m : ℝ) * τ)) +
        gradLInfNorm L N (refN aₗ bₗ L N p n ((m : ℝ) * τ)) +
        gradLInfNorm L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)) +
        lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)))) +
        lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)))) ≤ B₂)
    (hnum : ∀ m, (m = k - 1 ∨ m = k) →
      let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
      lInfNorm N (seq m).p + gradLInfNorm L N (seq m).p +
        lInfNorm N (seq m).n + gradLInfNorm L N (seq m).n ≤ B₂ + 1) :
    let R := 16 * (B₂ + 1) * (L + 1) * (h1Norm L N (errH1P aₗ bₗ L N τ p n k) +
      h1Norm L N (errH1P aₗ bₗ L N τ p n (k - 1)) +
      h1Norm L N (errH1N aₗ bₗ L N τ p n k) +
      h1Norm L N (errH1N aₗ bₗ L N τ p n (k - 1)) +
      l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) +
      l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ)))
    l2Norm L N (nonlinH1T1 aₗ bₗ L N τ p n φ k) ≤ R ∧
      l2Norm L N (nonlinH1T2 aₗ bₗ L N τ p n φ k) ≤ R := by
  dsimp only; set seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  have hphi_ref : ∀ m, (m = k - 1 ∨ m = k) →
      gradLInfNorm L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)) +
        lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)))) +
        lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)))) ≤ B₂ :=
    fun m hm ↦ by
      linarith [href m hm, lInfNorm_nonneg N (refP aₗ bₗ L N p n ((m : ℝ) * τ)),
        gradLInfNorm_nonneg L N (refP aₗ bₗ L N p n ((m : ℝ) * τ)),
        lInfNorm_nonneg N (refN aₗ bₗ L N p n ((m : ℝ) * τ)),
        gradLInfNorm_nonneg L N (refN aₗ bₗ L N p n ((m : ℝ) * τ))]
  have hnumP : ∀ m, (m = k - 1 ∨ m = k) →
      lInfNorm N (seq m).p + gradLInfNorm L N (seq m).p ≤ B₂ + 1 := fun m hm ↦ by
    have h := hnum m hm; dsimp only at h
    linarith [lInfNorm_nonneg N (seq m).n, gradLInfNorm_nonneg L N (seq m).n]
  have hnumN : ∀ m, (m = k - 1 ∨ m = k) →
      lInfNorm N (seq m).n + gradLInfNorm L N (seq m).n ≤ B₂ + 1 := fun m hm ↦ by
    have h := hnum m hm; dsimp only at h
    linarith [lInfNorm_nonneg N (seq m).p, gradLInfNorm_nonneg L N (seq m).p]
  have hphi_m : ∀ m : ℕ, gradL2Norm L N (errH1Phi aₗ bₗ L N τ p n φ m) +
      l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ m)) ≤
      (L + 1) * (h1Norm L N (errH1P aₗ bₗ L N τ p n m) +
        h1Norm L N (errH1N aₗ bₗ L N τ p n m) +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((m : ℝ) * τ))) := fun m ↦
    (errH1_phi_grad_add_lap_bound (aₗ := aₗ) (bₗ := bₗ) (τ := τ) (p := p) (n := n) (φ := φ)
      hL hp0 hn0 m).trans (mul_le_mul_of_nonneg_left
      (by linarith [l2Norm_le_h1Norm L N (errH1P aₗ bₗ L N τ p n m),
        l2Norm_le_h1Norm L N (errH1N aₗ bₗ L N τ p n m)]) (by positivity))
  have hphk := hphi_m k; have hphk1 := hphi_m (k - 1)
  have h1 := l2Norm_divAvgGrad_diff_le (L := L) hB₂
    (refP aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ)) (refP aₗ bₗ L N p n ((k : ℝ) * τ))
    (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ)) (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))
    (seq (k - 1)).p (seq k).p (seq (k - 1)).phi (seq k).phi
    (hnumP _ (Or.inl rfl)) (hnumP _ (Or.inr rfl))
    (hphi_ref _ (Or.inl rfl)) (hphi_ref _ (Or.inr rfl))
  have h2 := l2Norm_divAvgGrad_diff_le (L := L) hB₂
    (refN aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ)) (refN aₗ bₗ L N p n ((k : ℝ) * τ))
    (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ)) (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))
    (seq (k - 1)).n (seq k).n (seq (k - 1)).phi (seq k).phi
    (hnumN _ (Or.inl rfl)) (hnumN _ (Or.inr rfl))
    (hphi_ref _ (Or.inl rfl)) (hphi_ref _ (Or.inr rfl))
  have hB_le : 8 * B₂ ≤ 8 * (B₂ + 1) * (L + 1) := by nlinarith
  have hnnP : 0 ≤ h1Norm L N (errH1P aₗ bₗ L N τ p n k) +
      h1Norm L N (errH1P aₗ bₗ L N τ p n (k - 1)) := by
    exact add_nonneg (h1Norm_nonneg L N _) (h1Norm_nonneg L N _)
  have hnnN : 0 ≤ h1Norm L N (errH1N aₗ bₗ L N τ p n k) +
      h1Norm L N (errH1N aₗ bₗ L N τ p n (k - 1)) := by
    exact add_nonneg (h1Norm_nonneg L N _) (h1Norm_nonneg L N _)
  have hnnT : 0 ≤ l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) +
      l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ)) := by
    exact add_nonneg (l2Norm_nonneg L N _) (l2Norm_nonneg L N _)
  have h8 : 0 ≤ 8 * (B₂ + 1) := by positivity
  refine ⟨?_, ?_⟩
  · change l2Norm L N (nonlinH1T1 aₗ bₗ L N τ p n φ k) ≤
      8 * B₂ * (h1Norm L N (errH1P aₗ bₗ L N τ p n k) +
        h1Norm L N (errH1P aₗ bₗ L N τ p n (k - 1))) +
      8 * (B₂ + 1) * (gradL2Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) +
        l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ k)) +
        gradL2Norm L N (errH1Phi aₗ bₗ L N τ p n φ (k - 1)) +
        l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ (k - 1)))) at h1
    nlinarith [mul_le_mul_of_nonneg_right hB_le hnnP,
      mul_le_mul_of_nonneg_left (add_le_add hphk hphk1) h8]
  · rw [nonlinH1T2_def, ← neg_sub, l2Norm_neg]
    change l2Norm L N _ ≤
      8 * B₂ * (h1Norm L N (errH1N aₗ bₗ L N τ p n k) +
        h1Norm L N (errH1N aₗ bₗ L N τ p n (k - 1))) +
      8 * (B₂ + 1) * (gradL2Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) +
        l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ k)) +
        gradL2Norm L N (errH1Phi aₗ bₗ L N τ p n φ (k - 1)) +
        l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ (k - 1)))) at h2
    nlinarith [mul_le_mul_of_nonneg_right hB_le hnnN,
      mul_le_mul_of_nonneg_left (add_le_add hphk hphk1) h8]

end NonlinearH1

/-! ### 4. Discrete $H^1$ Energy Method, Induction, and Theorem 4.4 -/

section MainTheoremH1

/-- Combined squared discrete $H^1$ ion-error functional
$S^k = \|\tilde{e}_p^k\|_{H^1}^2 + \|\tilde{e}_n^k\|_{H^1}^2 +
\|e_p^k\|_{H^1}^2 + \|e_n^k\|_{H^1}^2$ used in the discrete Grönwall induction of Theorem 4.4. -/
noncomputable def errH1SumSq (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ)
    (p n : ℝ → ℝ × ℝ → ℝ) (k : ℕ) : ℝ :=
  h1Norm L N (errH1PTilde aₗ bₗ L N τ p n k) ^ 2 +
    h1Norm L N (errH1NTilde aₗ bₗ L N τ p n k) ^ 2 +
    h1Norm L N (errH1P aₗ bₗ L N τ p n k) ^ 2 +
    h1Norm L N (errH1N aₗ bₗ L N τ p n k) ^ 2

theorem errH1SumSq_def (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ)
    (p n : ℝ → ℝ × ℝ → ℝ) (k : ℕ) :
    errH1SumSq aₗ bₗ L N τ p n k =
      h1Norm L N (errH1PTilde aₗ bₗ L N τ p n k) ^ 2 +
        h1Norm L N (errH1NTilde aₗ bₗ L N τ p n k) ^ 2 +
        h1Norm L N (errH1P aₗ bₗ L N τ p n k) ^ 2 +
        h1Norm L N (errH1N aₗ bₗ L N τ p n k) ^ 2 := by
  rw [errH1SumSq]

private lemma pow4_le_sq_add_sq' (τ h : ℝ) : h ^ 4 ≤ (τ ^ 2 + h ^ 2) ^ 2 := by
  nlinarith [sq_nonneg τ, sq_nonneg h]

private lemma sq_add_sq_le_of_add_le' {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbd : a + b ≤ c * s) : a ^ 2 + b ^ 2 ≤ c ^ 2 * s ^ 2 := by
  have := pow_le_pow_left₀ (add_nonneg ha hb) hbd 2
  nlinarith [mul_nonneg ha hb, show (c * s) ^ 2 = c ^ 2 * s ^ 2 by ring]

private lemma h4_mul_sq_le' {c τ h x : ℝ} (hx : 0 ≤ x) (hxh : x ≤ c * h ^ 2) :
    x ^ 2 ≤ c ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
  have := pow_le_pow_left₀ hx hxh 2
  have := mul_le_mul_of_nonneg_left (pow4_le_sq_add_sq' τ h) (sq_nonneg c)
  linarith [show (c * h ^ 2) ^ 2 = c ^ 2 * h ^ 4 by ring]

private lemma sq_sum6_le (a b c d e f : ℝ) :
    (a + b + c + d + e + f) ^ 2 ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (a - f), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (b - f),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (c - f), sq_nonneg (d - e), sq_nonneg (d - f),
    sq_nonneg (e - f)]

private lemma telescope_gronwall_sum' {S : ℕ → ℝ} {A β : ℝ} {r : ℕ}
    (hSnn : ∀ i ≤ r, 0 ≤ S i) (hβ : 0 ≤ β)
    (hstep : ∀ l, 1 ≤ l → l ≤ r → S (l + 1) - S l ≤ A + β * (S l + S (l - 1))) :
    S (r + 1) ≤ S 1 + (r : ℝ) * A + 2 * β * ∑ i ∈ Finset.range (r + 1), S i := by
  have htele : S (r + 1) - S 1 = ∑ j ∈ Finset.range r, (S (j + 2) - S (j + 1)) := by
    simpa only [Nat.zero_add] using (Finset.sum_range_sub (fun j ↦ S (j + 1)) r).symm
  have hsum_le : ∑ j ∈ Finset.range r, (S (j + 2) - S (j + 1)) ≤
      (r : ℝ) * A + β * (∑ j ∈ Finset.range r, S (j + 1) + ∑ j ∈ Finset.range r, S j) := by
    refine (Finset.sum_le_sum (g := fun j ↦ A + β * (S (j + 1) + S j)) fun j hj ↦ ?_).trans_eq ?_
    · simpa only [Nat.add_sub_cancel] using
        hstep (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) (Finset.mem_range.mp hj)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range r, S (j + 1) ≤ ∑ i ∈ Finset.range (r + 1), S i := by
    rw [Finset.sum_range_succ' S r]; linarith [hSnn 0 (Nat.zero_le r)]
  have h2 : ∑ j ∈ Finset.range r, S j ≤ ∑ i ∈ Finset.range (r + 1), S i := by
    rw [Finset.sum_range_succ S r]; linarith [hSnn r le_rfl]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hβ; linarith

section EnergyHelpers

variable {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}

private lemma h1Inner_laplacianH_self (u : GridFun N) :
    h1Inner L N (laplacianH L N u) u =
      -(gradL2Norm L N u ^ 2 + l2Norm L N (laplacianH L N u) ^ 2) := by
  rw [h1Inner_comm, h1Inner_eq_l2Inner_sub_laplacianH, l2Inner_sub_left, l2Inner_comm L N u,
    ← l2Norm_sq]
  have hsbp := summation_by_parts_laplacian L N u u
  rw [← gradL2Norm_sq] at hsbp; linarith

private lemma h1Inner_eq_l2Inner_sub_l2Inner_laplacianH (f v : GridFun N) :
    h1Inner L N f v = l2Inner L N f v - l2Inner L N f (laplacianH L N v) := by
  rw [h1Inner_comm, h1Inner_eq_l2Inner_sub_laplacianH, l2Inner_sub_left, l2Inner_comm L N v f,
    l2Inner_comm L N (laplacianH L N v) f]

private lemma step1_h1_species_bound (hτ : 0 < τ) (hτ1 : τ < 1) {eTilde T0 R : GridFun N}
    (heq : τ⁻¹ • (eTilde - 0) = laplacianH L N eTilde + T0 + R ∨
      τ⁻¹ • (eTilde - 0) = laplacianH L N eTilde - T0 + R) :
    h1Norm L N eTilde ^ 2 ≤ 2 * τ ^ 2 * h1Norm L N R ^ 2 + 3 * l2Norm L N T0 ^ 2 := by
  have hlap := h1Inner_laplacianH_self (L := L) eTilde
  have hT0 := h1Inner_eq_l2Inner_sub_l2Inner_laplacianH (L := L) T0 eTilde
  have hinner : τ⁻¹ * h1Norm L N eTilde ^ 2 + gradL2Norm L N eTilde ^ 2 +
      l2Norm L N (laplacianH L N eTilde) ^ 2 ≤
      |l2Inner L N T0 eTilde| + |l2Inner L N T0 (laplacianH L N eTilde)| +
        |h1Inner L N R eTilde| := by
    rcases heq with h | h <;> have ht := congrArg (fun z ↦ h1Inner L N z eTilde) h
    · simp only [sub_zero, h1Inner_smul_left, h1Inner_add_left, ← h1Norm_sq] at ht
      linarith [le_abs_self (l2Inner L N T0 eTilde),
        neg_le_abs (l2Inner L N T0 (laplacianH L N eTilde)), le_abs_self (h1Inner L N R eTilde)]
    · simp only [sub_zero, h1Inner_smul_left, h1Inner_add_left, h1Inner_sub_left, ← h1Norm_sq] at ht
      linarith [neg_le_abs (l2Inner L N T0 eTilde),
        le_abs_self (l2Inner L N T0 (laplacianH L N eTilde)), le_abs_self (h1Inner L N R eTilde)]
  have hmul : h1Norm L N eTilde ^ 2 + τ * gradL2Norm L N eTilde ^ 2 +
      τ * l2Norm L N (laplacianH L N eTilde) ^ 2 ≤
      τ * |l2Inner L N T0 eTilde| + τ * |l2Inner L N T0 (laplacianH L N eTilde)| +
        τ * |h1Inner L N R eTilde| := by
    have hm := mul_le_mul_of_nonneg_left hinner hτ.le
    rwa [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul, mul_add, mul_add] at hm
  have hcs1 : |l2Inner L N T0 eTilde| ≤ l2Norm L N T0 * h1Norm L N eTilde :=
    (abs_l2Inner_le L N T0 eTilde).trans
      (mul_le_mul_of_nonneg_left (l2Norm_le_h1Norm L N eTilde) (l2Norm_nonneg L N T0))
  have hcs2 := abs_l2Inner_le L N T0 (laplacianH L N eTilde)
  have hcs3 := abs_h1Inner_le L N R eTilde
  have hm1 := mul_le_mul_of_nonneg_left hcs1 hτ.le
  have hm2 := mul_le_mul_of_nonneg_left hcs2 hτ.le
  have hm3 := mul_le_mul_of_nonneg_left hcs3 hτ.le
  have hy1 : τ * (l2Norm L N T0 * h1Norm L N eTilde) ≤
      (1 / 4 : ℝ) * h1Norm L N eTilde ^ 2 + τ ^ 2 * l2Norm L N T0 ^ 2 := by
    nlinarith [sq_nonneg (h1Norm L N eTilde / 2 - τ * l2Norm L N T0)]
  have hy2 : τ * (l2Norm L N T0 * l2Norm L N (laplacianH L N eTilde)) ≤
      (τ / 2) * l2Norm L N (laplacianH L N eTilde) ^ 2 + (τ / 2) * l2Norm L N T0 ^ 2 := by
    nlinarith [sq_nonneg (l2Norm L N (laplacianH L N eTilde) - l2Norm L N T0), hτ]
  have hy3 : τ * (h1Norm L N R * h1Norm L N eTilde) ≤
      (1 / 4 : ℝ) * h1Norm L N eTilde ^ 2 + τ ^ 2 * h1Norm L N R ^ 2 := by
    nlinarith [sq_nonneg (h1Norm L N eTilde / 2 - τ * h1Norm L N R)]
  have h3 : (2 * τ ^ 2 + τ) * l2Norm L N T0 ^ 2 ≤ 3 * l2Norm L N T0 ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith [sq_nonneg (gradL2Norm L N eTilde), sq_nonneg (l2Norm L N (laplacianH L N eTilde))]

private lemma stepK_h1_species_growth (hL : 0 < L) (hτ : 0 < τ) {eNext eCurr Tnl R : GridFun N}
    (hmNext : IsMeanZero eNext) (hmCurr : IsMeanZero eCurr)
    (heq : τ⁻¹ • (eNext - eCurr) = (1 / 2 : ℝ) • laplacianH L N (eNext + eCurr) + Tnl + R) :
    h1Norm L N eNext ^ 2 - h1Norm L N eCurr ^ 2 ≤
      τ * (L ^ 2 + 1) * (l2Norm L N Tnl ^ 2 + l2Norm L N R ^ 2) := by
  set v := eNext + eCurr; set f := Tnl + R
  have heq' : τ⁻¹ • (eNext - eCurr) = (1 / 2 : ℝ) • laplacianH L N v + f := by
    rw [heq, add_assoc]
  have ht := congrArg (fun z ↦ h1Inner L N z v) heq'
  rw [h1Inner_smul_left, h1Inner_sub_add_eq, h1Inner_add_left, h1Inner_smul_left,
    h1Inner_laplacianH_self, h1Inner_eq_l2Inner_sub_l2Inner_laplacianH] at ht
  have hv_l2 := l2Norm_le_mul_gradL2Norm hL (isMeanZero_add hmNext hmCurr)
  have h1 : |l2Inner L N f v| ≤
      (1 / 2 : ℝ) * gradL2Norm L N v ^ 2 + (L ^ 2 / 2) * l2Norm L N f ^ 2 := by
    have hcs := (abs_l2Inner_le L N f v).trans
      (mul_le_mul_of_nonneg_left hv_l2 (l2Norm_nonneg L N f))
    nlinarith [sq_nonneg (gradL2Norm L N v - L * l2Norm L N f)]
  have h2 : |l2Inner L N f (laplacianH L N v)| ≤
      (1 / 2 : ℝ) * l2Norm L N (laplacianH L N v) ^ 2 + (1 / 2 : ℝ) * l2Norm L N f ^ 2 := by
    have hcs := abs_l2Inner_le L N f (laplacianH L N v)
    nlinarith [sq_nonneg (l2Norm L N (laplacianH L N v) - l2Norm L N f)]
  have hf_sq : l2Norm L N f ^ 2 ≤ 2 * (l2Norm L N Tnl ^ 2 + l2Norm L N R ^ 2) := by
    have htri := pow_le_pow_left₀ (l2Norm_nonneg L N f) (l2Norm_add_le L N Tnl R) 2
    nlinarith [sq_nonneg (l2Norm L N Tnl - l2Norm L N R)]
  have hdiv : τ⁻¹ * (h1Norm L N eNext ^ 2 - h1Norm L N eCurr ^ 2) ≤
      (L ^ 2 + 1) * (l2Norm L N Tnl ^ 2 + l2Norm L N R ^ 2) := by
    have hpre : τ⁻¹ * (h1Norm L N eNext ^ 2 - h1Norm L N eCurr ^ 2) ≤
        ((L ^ 2 + 1) / 2) * l2Norm L N f ^ 2 := by
      linarith [le_abs_self (l2Inner L N f v), neg_le_abs (l2Inner L N f (laplacianH L N v))]
    have hm := mul_le_mul_of_nonneg_left hf_sq (show 0 ≤ (L ^ 2 + 1) / 2 by positivity)
    linarith
  have hm := mul_le_mul_of_nonneg_left hdiv hτ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul, ← mul_assoc] at hm

private lemma errH1_phi_gradH1_sq_le (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (m : ℕ) :
    gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ m) ^ 2 ≤
      3 * (L ^ 2 + 1) * (h1Norm L N (errH1P aₗ bₗ L N τ p n m) ^ 2 +
        h1Norm L N (errH1N aₗ bₗ L N τ p n m) ^ 2 +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((m : ℝ) * τ)) ^ 2) := by
  set a := l2Norm L N (errH1P aₗ bₗ L N τ p n m); set b := l2Norm L N (errH1N aₗ bₗ L N τ p n m)
  set c := l2Norm L N (truncPhi aₗ bₗ L N p n φ ((m : ℝ) * τ))
  have h2 := pow_le_pow_left₀ (gradH1Norm_nonneg L N _)
    (errH1_phi_gradH1_bound (aₗ := aₗ) (bₗ := bₗ) (τ := τ) (p := p) (n := n) (φ := φ)
      hL hp0 hn0 m) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  have ha := pow_le_pow_left₀ (l2Norm_nonneg L N _)
    (l2Norm_le_h1Norm L N (errH1P aₗ bₗ L N τ p n m)) 2
  have hb := pow_le_pow_left₀ (l2Norm_nonneg L N _)
    (l2Norm_le_h1Norm L N (errH1N aₗ bₗ L N τ p n m)) 2
  have h3 : (a + b + c) ^ 2 ≤ 3 * (h1Norm L N (errH1P aₗ bₗ L N τ p n m) ^ 2 +
      h1Norm L N (errH1N aₗ bₗ L N τ p n m) ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ L ^ 2 + 1 by positivity)]

private lemma errH1SumSq_step_growth {B₂ Ctr h : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hB₂ : 0 < B₂)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) {k : ℕ} (hk : 1 ≤ k)
    (hpk : l2Inner L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ))) (constOne N) ≠ 0)
    (hpk1 : l2Inner L N (interpGrid aₗ bₗ L N (p (((k + 1 : ℕ) : ℝ) * τ))) (constOne N) ≠ 0)
    (hnk : l2Inner L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ))) (constOne N) ≠ 0)
    (hnk1 : l2Inner L N (interpGrid aₗ bₗ L N (n (((k + 1 : ℕ) : ℝ) * τ))) (constOne N) ≠ 0)
    (hpref_k : refP aₗ bₗ L N p n ((k : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (hnref_k : refN aₗ bₗ L N p n ((k : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (hpref : refP aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (hnref : refN aₗ bₗ L N p n (((k + 1 : ℕ) : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (href : ∀ m, (m = k - 1 ∨ m = k) →
      lInfNorm N (refP aₗ bₗ L N p n ((m : ℝ) * τ)) +
        gradLInfNorm L N (refP aₗ bₗ L N p n ((m : ℝ) * τ)) +
        lInfNorm N (refN aₗ bₗ L N p n ((m : ℝ) * τ)) +
        gradLInfNorm L N (refN aₗ bₗ L N p n ((m : ℝ) * τ)) +
        gradLInfNorm L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)) +
        lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)))) +
        lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)))) ≤ B₂)
    (hnum : ∀ m, (m = k - 1 ∨ m = k) →
      let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
      lInfNorm N (seq m).p + gradLInfNorm L N (seq m).p +
        lInfNorm N (seq m).n + gradLInfNorm L N (seq m).n ≤ B₂ + 1)
    (htr_pn : l2Norm L N (truncP aₗ bₗ L N τ p n φ k) +
      l2Norm L N (truncN aₗ bₗ L N τ p n φ k) ≤ Ctr * (τ ^ 2 + h ^ 2))
    (htr_phik : l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) ≤ Ctr * h ^ 2)
    (htr_phip : l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ)) ≤ Ctr * h ^ 2) :
    let K := 4 * (L ^ 2 + 1) * (1536 * (B₂ + 1) ^ 2 * (L + 1) ^ 2 + 1)
    errH1SumSq aₗ bₗ L N τ p n (k + 1) - errH1SumSq aₗ bₗ L N τ p n k ≤
      3 * K * τ * Ctr ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 +
        K * τ * (errH1SumSq aₗ bₗ L N τ p n k + errH1SumSq aₗ bₗ L N τ p n (k - 1)) := by
  dsimp only; set Mnl : ℝ := 1536 * (B₂ + 1) ^ 2 * (L + 1) ^ 2
  set K : ℝ := 4 * (L ^ 2 + 1) * (Mnl + 1)
  set eP := errH1P aₗ bₗ L N τ p n; set eN := errH1N aₗ bₗ L N τ p n
  set ePT := errH1PTilde aₗ bₗ L N τ p n; set eNT := errH1NTilde aₗ bₗ L N τ p n
  set S := errH1SumSq aₗ bₗ L N τ p n
  set rp2 := l2Norm L N (truncP aₗ bₗ L N τ p n φ k) ^ 2
  set rn2 := l2Norm L N (truncN aₗ bₗ L N τ p n φ k) ^ 2
  set rf_k := l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) ^ 2
  set rf_p := l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ)) ^ 2
  have hgP := stepK_h1_species_growth hL hτ (errH1PTilde_isMeanZero (n := n) hL hτ hp0 (k + 1) hpk1)
    (errH1P_isMeanZero (n := n) hL hp0 k hpk) (errH1_step_p_eq (n := n) (φ := φ) hτ hk)
  have hgN := stepK_h1_species_growth hL hτ (errH1NTilde_isMeanZero (p := p) hL hτ hn0 (k + 1) hnk1)
    (errH1N_isMeanZero (p := p) hL hn0 k hnk) (errH1_step_n_eq (p := p) (φ := φ) hτ hk)
  have hck := lemma_h1_projection_error_contraction (τ := τ) hL hp0 hn0 k hpref_k hnref_k
  have hck1 := lemma_h1_projection_error_contraction (τ := τ) hL hp0 hn0 (k + 1) hpref hnref
  have hSdiff : S (k + 1) - S k ≤ 2 * ((h1Norm L N (ePT (k + 1)) ^ 2 - h1Norm L N (eP k) ^ 2) +
      (h1Norm L N (eNT (k + 1)) ^ 2 - h1Norm L N (eN k) ^ 2)) := by
    dsimp only [S, eP, eN, ePT, eNT]; rw [errH1SumSq_def, errH1SumSq_def]
    linarith [hck.1, hck.2, hck1.1, hck1.2, sq_nonneg (h1Norm L N (eP k - ePT k)),
      sq_nonneg (h1Norm L N (eN k - eNT k)), sq_nonneg (h1Norm L N (eP (k + 1) - ePT (k + 1))),
      sq_nonneg (h1Norm L N (eN (k + 1) - eNT (k + 1)))]
  obtain ⟨hT1, hT2⟩ := lemma_nonlin_h1_bound (τ := τ) hL hB₂ hp0 hn0 k href hnum
  have hpn_le : ∀ m, h1Norm L N (eP m) ^ 2 + h1Norm L N (eN m) ^ 2 ≤ S m := fun m ↦ by
    dsimp only [S, eP, eN]; rw [errH1SumSq_def]
    linarith [sq_nonneg (h1Norm L N (ePT m)), sq_nonneg (h1Norm L N (eNT m))]
  have hTsq : ∀ (g : GridFun N), l2Norm L N g ≤ 16 * (B₂ + 1) * (L + 1) *
      (h1Norm L N (eP k) + h1Norm L N (eP (k - 1)) + h1Norm L N (eN k) + h1Norm L N (eN (k - 1)) +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ))) →
      l2Norm L N g ^ 2 ≤ Mnl * (rf_k + rf_p + S k + S (k - 1)) := fun g hg ↦ by
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg L N g) hg 2
    have h6 := sq_sum6_le (h1Norm L N (eP k)) (h1Norm L N (eP (k - 1)))
      (h1Norm L N (eN k)) (h1Norm L N (eN (k - 1)))
      (l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)))
      (l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ)))
    have hsum_le : h1Norm L N (eP k) ^ 2 + h1Norm L N (eP (k - 1)) ^ 2 +
        h1Norm L N (eN k) ^ 2 + h1Norm L N (eN (k - 1)) ^ 2 + rf_k + rf_p ≤
        rf_k + rf_p + S k + S (k - 1) := by linarith [hpn_le k, hpn_le (k - 1)]
    have hc : 0 ≤ (16 * (B₂ + 1) * (L + 1)) ^ 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left
      (h6.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))) hc
    have hMnl_eq : (16 * (B₂ + 1) * (L + 1)) ^ 2 * 6 = Mnl := by dsimp only [Mnl]; ring
    rw [mul_pow] at hsq; linarith
  have hT1_sq := hTsq _ hT1; have hT2_sq := hTsq _ hT2
  have hpn_sq := sq_add_sq_le_of_add_le' (l2Norm_nonneg L N _) (l2Norm_nonneg L N _) htr_pn
  have hrf_k_sq := h4_mul_sq_le' (τ := τ) (l2Norm_nonneg L N _) htr_phik
  have hrf_p_sq := h4_mul_sq_le' (τ := τ) (l2Norm_nonneg L N _) htr_phip
  have hSnn : ∀ m, 0 ≤ S m := fun m ↦ by dsimp only [S]; rw [errH1SumSq_def]; positivity
  have hinner : 2 * (L ^ 2 + 1) * (2 * Mnl * (rf_k + rf_p + S k + S (k - 1)) + (rp2 + rn2)) ≤
      K * (rp2 + rn2 + rf_k + rf_p + S k + S (k - 1)) := by
    have hnn1 : 0 ≤ rf_k + rf_p + S k + S (k - 1) := by
      have h1 : 0 ≤ rf_k := sq_nonneg _
      have h2 : 0 ≤ rf_p := sq_nonneg _
      linarith only [h1, h2, hSnn k, hSnn (k - 1)]
    have hnn2 : 0 ≤ rp2 + rn2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hMnl_nn : 0 ≤ Mnl := by dsimp only [Mnl]; positivity
    have hL2_nn : 0 ≤ L ^ 2 + 1 := by positivity
    rw [← sub_nonneg]
    have hdiff : K * (rp2 + rn2 + rf_k + rf_p + S k + S (k - 1)) -
        2 * (L ^ 2 + 1) * (2 * Mnl * (rf_k + rf_p + S k + S (k - 1)) + (rp2 + rn2)) =
        4 * (L ^ 2 + 1) * (rf_k + rf_p + S k + S (k - 1)) +
          2 * (L ^ 2 + 1) * (2 * Mnl + 1) * (rp2 + rn2) := by
      dsimp only [K]; ring
    rw [hdiff]; positivity
  have hKnn : 0 ≤ K * τ := by dsimp only [K, Mnl]; positivity
  have htr_tot := mul_le_mul_of_nonneg_left (show rp2 + rn2 + rf_k + rf_p ≤
    3 * Ctr ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 by linarith only [hpn_sq, hrf_k_sq, hrf_p_sq]) hKnn
  have hmul_inner := mul_le_mul_of_nonneg_left hinner hτ.le
  have hmul_T := mul_le_mul_of_nonneg_left (add_le_add hT1_sq hT2_sq)
    (show 0 ≤ 2 * (τ * (L ^ 2 + 1)) by positivity)
  linarith only [hSdiff, hgP, hgN, hmul_T, hmul_inner, htr_tot]

private lemma step1_h1_sumSq_bound {B₂ Ctr Ctr1 : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N))
    (hr0 : lInfNorm N (refP aₗ bₗ L N p n 0) + gradLInfNorm L N (refP aₗ bₗ L N p n 0) +
      lInfNorm N (refN aₗ bₗ L N p n 0) + gradLInfNorm L N (refN aₗ bₗ L N p n 0) +
      gradLInfNorm L N (refPhi aₗ bₗ L N φ 0) +
      lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ 0))) +
      lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ 0))) ≤ B₂)
    (hadm1 : refP aₗ bₗ L N p n ((1 : ℕ) * τ) ∈
        AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)) ∧
      refN aₗ bₗ L N p n ((1 : ℕ) * τ) ∈ AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (htr_phi0 : l2Norm L N (truncPhi aₗ bₗ L N p n φ 0) ≤ Ctr * (meshSize L N) ^ 2)
    (htr0 : h1Norm L N (truncP0 aₗ bₗ L N τ p n φ) + h1Norm L N (truncN0 aₗ bₗ L N τ p n φ) ≤
      Ctr1 * (τ + (meshSize L N) ^ 2)) :
    errH1SumSq aₗ bₗ L N τ p n 1 ≤
      (8 * Ctr1 ^ 2 + 48 * B₂ ^ 2 * (L + 1) ^ 2 * Ctr ^ 2) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2 := by
  set h := meshSize L N
  have hrP0 : lInfNorm N (refP aₗ bₗ L N p n 0) + gradLInfNorm L N (refP aₗ bₗ L N p n 0) ≤ B₂ := by
    linarith [lInfNorm_nonneg N (refN aₗ bₗ L N p n 0),
      gradLInfNorm_nonneg L N (refN aₗ bₗ L N p n 0),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ 0),
      lInfNorm_nonneg N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ 0))),
      lInfNorm_nonneg N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ 0)))]
  have hrN0 : lInfNorm N (refN aₗ bₗ L N p n 0) + gradLInfNorm L N (refN aₗ bₗ L N p n 0) ≤ B₂ := by
    linarith [lInfNorm_nonneg N (refP aₗ bₗ L N p n 0),
      gradLInfNorm_nonneg L N (refP aₗ bₗ L N p n 0),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ 0),
      lInfNorm_nonneg N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ 0))),
      lInfNorm_nonneg N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ 0)))]
  have hphi0 : gradL2Norm L N (errH1Phi aₗ bₗ L N τ p n φ 0) +
      l2Norm L N (laplacianH L N (errH1Phi aₗ bₗ L N τ p n φ 0)) ≤ (L + 1) * (Ctr * h ^ 2) := by
    have h1 := errH1_phi_grad_add_lap_bound (aₗ := aₗ) (bₗ := bₗ) (τ := τ) (p := p) (n := n)
      (φ := φ) hL hp0 hn0 0
    rw [errH1P_zero hp0.ne', errH1N_zero hn0.ne', l2Norm_zero, zero_add, zero_add, Nat.cast_zero,
      zero_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htr_phi0 (by positivity))
  have hT0_sq : ∀ w : GridFun N, lInfNorm N w + gradLInfNorm L N w ≤ B₂ →
      l2Norm L N (divAvgGrad L N w (errH1Phi aₗ bₗ L N τ p n φ 0)) ^ 2 ≤
        4 * B₂ ^ 2 * (L + 1) ^ 2 * Ctr ^ 2 * h ^ 4 := fun w hw ↦ by
    have h1 := (divAvgGrad_l2Norm_le_w1Inf_h2 (L := L) w (errH1Phi aₗ bₗ L N τ p n φ 0)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hw zero_le_two) hphi0
        (add_nonneg (gradL2Norm_nonneg L N _) (l2Norm_nonneg L N _))
        (by linarith [lInfNorm_nonneg N w, gradLInfNorm_nonneg L N w]))
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg L N _) h1 2
    linarith [show (2 * B₂ * ((L + 1) * (Ctr * h ^ 2))) ^ 2 =
      4 * B₂ ^ 2 * (L + 1) ^ 2 * Ctr ^ 2 * h ^ 4 by ring]
  have heqP1 := errH1_step0_p_eq (n := n) (φ := φ) hτ hp0.ne'; rw [errH1P_zero hp0.ne'] at heqP1
  have heqN1 := errH1_step0_n_eq (p := p) (φ := φ) hτ hn0.ne'; rw [errH1N_zero hn0.ne'] at heqN1
  have hbP1 := step1_h1_species_bound hτ hτ1 (Or.inl heqP1)
  have hbN1 := step1_h1_species_bound hτ hτ1 (Or.inr heqN1)
  have hcon1 := lemma_h1_projection_error_contraction (τ := τ) hL hp0 hn0 1 hadm1.1 hadm1.2
  have hR0_sq := sq_add_sq_le_of_add_le' (h1Norm_nonneg L N _) (h1Norm_nonneg L N _) htr0
  have hS1_tilde : errH1SumSq aₗ bₗ L N τ p n 1 ≤
      2 * (h1Norm L N (errH1PTilde aₗ bₗ L N τ p n 1) ^ 2 +
        h1Norm L N (errH1NTilde aₗ bₗ L N τ p n 1) ^ 2) := by
    rw [errH1SumSq_def]; linarith [hcon1.1, hcon1.2,
      sq_nonneg (h1Norm L N (errH1P aₗ bₗ L N τ p n 1 - errH1PTilde aₗ bₗ L N τ p n 1)),
      sq_nonneg (h1Norm L N (errH1N aₗ bₗ L N τ p n 1 - errH1NTilde aₗ bₗ L N τ p n 1))]
  have hsqτ : τ ^ 2 * (τ + h ^ 2) ^ 2 ≤ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (τ - h ^ 2)] :
      (τ + h ^ 2) ^ 2 ≤ 2 * (τ ^ 2 + h ^ 4)) (sq_nonneg τ)
    have h3 : τ ^ 2 * h ^ 4 ≤ h ^ 4 := mul_le_of_le_one_left (by positivity) (by nlinarith)
    nlinarith [sq_nonneg (τ * h)]
  linarith [mul_le_mul_of_nonneg_left hR0_sq (show 0 ≤ 4 * τ ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hsqτ (show 0 ≤ 4 * Ctr1 ^ 2 by positivity),
    hT0_sq _ hrP0, hT0_sq _ hrN0,
    mul_le_mul_of_nonneg_left (pow4_le_sq_add_sq' τ h)
      (show 0 ≤ 48 * B₂ ^ 2 * (L + 1) ^ 2 * Ctr ^ 2 by positivity)]

private lemma errH1_components_le_of_sumSq {M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (h : errH1SumSq aₗ bₗ L N τ p n k + gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) ^ 2 ≤ M ^ 2) :
    h1Norm L N (errH1P aₗ bₗ L N τ p n k) ≤ M ∧ h1Norm L N (errH1N aₗ bₗ L N τ p n k) ≤ M ∧
    h1Norm L N (errH1PTilde aₗ bₗ L N τ p n k) ≤ M ∧
    h1Norm L N (errH1NTilde aₗ bₗ L N τ p n k) ≤ M ∧
    gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) ≤ M := by
  have hle : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ M ^ 2 → x ≤ M := fun x hx hq ↦ by nlinarith
  rw [errH1SumSq_def] at h
  refine ⟨hle _ (h1Norm_nonneg L N _) ?_, hle _ (h1Norm_nonneg L N _) ?_,
    hle _ (h1Norm_nonneg L N _) ?_, hle _ (h1Norm_nonneg L N _) ?_,
    hle _ (gradH1Norm_nonneg L N _) ?_⟩ <;>
    linarith [sq_nonneg (h1Norm L N (errH1PTilde aₗ bₗ L N τ p n k)),
      sq_nonneg (h1Norm L N (errH1NTilde aₗ bₗ L N τ p n k)),
      sq_nonneg (h1Norm L N (errH1P aₗ bₗ L N τ p n k)),
      sq_nonneg (h1Norm L N (errH1N aₗ bₗ L N τ p n k)),
      sq_nonneg (gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ k))]

private lemma w1Inf_bound_from_h1_err {T C₀ B₂ C : ℝ} (hL : 0 < L) (hC : 0 < C) (hτ : 0 < τ)
    (hcfl : τ ≤ C₀ * meshSize L N)
    (hhM : meshSize L N < 1 / (4 * Real.sqrt (C * Real.exp (C * T)) * (C₀ ^ 2 + 1))) {j : ℕ}
    (hj : (j : ℝ) * τ ≤ T)
    (href : lInfNorm N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) +
      gradLInfNorm L N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) +
      lInfNorm N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) +
      gradLInfNorm L N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) +
      gradLInfNorm L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)) +
      lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)))) +
      lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)))) ≤ B₂)
    (herr : errH1SumSq aₗ bₗ L N τ p n j +
        gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ j) ^ 2 ≤
      C * Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2) :
    let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
    lInfNorm N (seq j).p + gradLInfNorm L N (seq j).p +
      lInfNorm N (seq j).n + gradLInfNorm L N (seq j).n ≤ B₂ + 1 := by
  set h := meshSize L N; have hh : 0 < h := meshSize_pos hL
  set M_ind := 4 * Real.sqrt (C * Real.exp (C * T)) * (C₀ ^ 2 + 1)
  have hM_ind : 0 < M_ind := by positivity
  set seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  set ePj := errH1P aₗ bₗ L N τ p n j; set eNj := errH1N aₗ bₗ L N τ p n j
  have herrT : errH1SumSq aₗ bₗ L N τ p n j +
      gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ j) ^ 2 ≤
      (Real.sqrt (C * Real.exp (C * T)) * (τ ^ 2 + h ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hj hC.le])) hC.le) (sq_nonneg _))
  rcases errH1_components_le_of_sumSq (by positivity) herrT with ⟨hep, hen, _, _, _⟩
  have hinv : lInfNorm N ePj + gradLInfNorm L N ePj +
      lInfNorm N eNj + gradLInfNorm L N eNj ≤ 1 := by
    have h1 := (lInfNorm_le_inv_mul_l2Norm hL ePj).trans
      (mul_le_mul_of_nonneg_left (l2Norm_le_h1Norm L N ePj) (inv_nonneg.mpr hh.le))
    have h2 := (gradLInfNorm_le_inv_mul_gradL2Norm hL ePj).trans
      (mul_le_mul_of_nonneg_left (gradL2Norm_le_h1Norm L N ePj) (inv_nonneg.mpr hh.le))
    have h3 := (lInfNorm_le_inv_mul_l2Norm hL eNj).trans
      (mul_le_mul_of_nonneg_left (l2Norm_le_h1Norm L N eNj) (inv_nonneg.mpr hh.le))
    have h4 := (gradLInfNorm_le_inv_mul_gradL2Norm hL eNj).trans
      (mul_le_mul_of_nonneg_left (gradL2Norm_le_h1Norm L N eNj) (inv_nonneg.mpr hh.le))
    have hτh : τ ^ 2 + h ^ 2 ≤ (C₀ ^ 2 + 1) * h ^ 2 := by nlinarith [pow_le_pow_left₀ hτ.le hcfl 2]
    have hstep := mul_le_mul_of_nonneg_left hτh
      (show 0 ≤ 4 * Real.sqrt (C * Real.exp (C * T)) by positivity)
    have hmul := mul_le_mul_of_nonneg_left (by dsimp only [M_ind]; linarith :
      2 * (h1Norm L N ePj + h1Norm L N eNj) ≤ M_ind * h ^ 2) (inv_nonneg.mpr hh.le)
    have hsimp : h⁻¹ * (M_ind * h ^ 2) = M_ind * h := by field_simp [hh.ne']
    linarith [(lt_div_iff₀ hM_ind).mp hhM]
  have htri_p : lInfNorm N (seq j).p ≤
      lInfNorm N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) + lInfNorm N ePj := by
    rw [show (seq j).p = refP aₗ bₗ L N p n ((j : ℝ) * τ) - ePj by
      dsimp only [ePj]; rw [errH1P_def]; ext q; simp only [Pi.sub_apply]; ring]
    exact lInfNorm_sub_le N _ _
  have htri_gp : gradLInfNorm L N (seq j).p ≤
      gradLInfNorm L N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) + gradLInfNorm L N ePj := by
    rw [show (seq j).p = refP aₗ bₗ L N p n ((j : ℝ) * τ) + (-ePj) by
      dsimp only [ePj]; rw [errH1P_def]; ext q
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring,
      ← gradLInfNorm_neg L N ePj]
    exact gradLInfNorm_add_le L N _ _
  have htri_n : lInfNorm N (seq j).n ≤
      lInfNorm N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) + lInfNorm N eNj := by
    rw [show (seq j).n = refN aₗ bₗ L N p n ((j : ℝ) * τ) - eNj by
      dsimp only [eNj]; rw [errH1N_def]; ext q; simp only [Pi.sub_apply]; ring]
    exact lInfNorm_sub_le N _ _
  have htri_gn : gradLInfNorm L N (seq j).n ≤
      gradLInfNorm L N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) + gradLInfNorm L N eNj := by
    rw [show (seq j).n = refN aₗ bₗ L N p n ((j : ℝ) * τ) + (-eNj) by
      dsimp only [eNj]; rw [errH1N_def]; ext q
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring,
      ← gradLInfNorm_neg L N eNj]
    exact gradLInfNorm_add_le L N _ _
  linarith [gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)),
    lInfNorm_nonneg N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)))),
    lInfNorm_nonneg N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ))))]

private lemma combine_phi_h1_err_sq {Ctr C₄ C : ℝ} (hL : 0 < L) (hτ : 0 ≤ τ) (hC : 0 < C)
    (hCcomb : (3 * (L ^ 2 + 1) + 1) * C₄ + 3 * (L ^ 2 + 1) * Ctr ^ 2 ≤ C)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) {j : ℕ}
    (htrj : l2Norm L N (truncPhi aₗ bₗ L N p n φ ((j : ℝ) * τ)) ≤ Ctr * (meshSize L N) ^ 2)
    (hSj : errH1SumSq aₗ bₗ L N τ p n j ≤
      C₄ * Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2) :
    errH1SumSq aₗ bₗ L N τ p n j + gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ j) ^ 2 ≤
      C * Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2 := by
  set h := meshSize L N
  have hphij := errH1_phi_gradH1_sq_le (τ := τ) (φ := φ) hL hp0 hn0 j
  have htr_sq := h4_mul_sq_le' (τ := τ) (l2Norm_nonneg L N _) htrj
  have hpnj : h1Norm L N (errH1P aₗ bₗ L N τ p n j) ^ 2 +
      h1Norm L N (errH1N aₗ bₗ L N τ p n j) ^ 2 ≤ errH1SumSq aₗ bₗ L N τ p n j := by
    rw [errH1SumSq_def]; linarith [sq_nonneg (h1Norm L N (errH1PTilde aₗ bₗ L N τ p n j)),
      sq_nonneg (h1Norm L N (errH1NTilde aₗ bₗ L N τ p n j))]
  linarith [mul_le_mul_of_nonneg_left (add_le_add hpnj htr_sq)
      (show 0 ≤ 3 * (L ^ 2 + 1) by positivity),
    mul_le_mul_of_nonneg_left hSj (show 0 ≤ 3 * (L ^ 2 + 1) + 1 by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity : 0 ≤ C * (j : ℝ) * τ))
      (show 0 ≤ 3 * (L ^ 2 + 1) * Ctr ^ 2 by positivity)) (sq_nonneg (τ ^ 2 + h ^ 2)),
    mul_le_mul_of_nonneg_right hCcomb
      (show 0 ≤ Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + h ^ 2) ^ 2 by positivity)]

end EnergyHelpers

/-- Core discrete $H^1$ induction for CNFDP2 (Section 4, Theorem 4.4): under
$C^3([0, T]; C^5_p(\Omega))$ regularity and the CFL condition $\tau \le C_0 h$, for sufficiently
small $\tau < \tau_0$ and $h < h_0$, every time level $0 \le k \le T / \tau$ satisfies the
uniform discrete $W^{1,\infty}$ bound and the exponential discrete $H^1$ / vector $H^1$ error
estimate with constants $B_2, C > 0$ independent of $h$, $\tau$, and $k$. -/
theorem theorem_h1_induction {aₗ bₗ L T C₀ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hC₀ : 0 < C₀) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 5 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 5 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 5 φ) :
    ∃ B₂ > 0, ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize L N < h₀ → τ ≤ C₀ * meshSize L N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ T →
        let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
        (lInfNorm N (seq k).p + gradLInfNorm L N (seq k).p +
          lInfNorm N (seq k).n + gradLInfNorm L N (seq k).n ≤ B₂ + 1) ∧
        (errH1SumSq aₗ bₗ L N τ p n k + gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) ^ 2 ≤
          C * Real.exp (C * (k : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2) := by
  have hp12 := hp.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 5)
  have hn12 := hn.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 5)
  have hφ12 := hφ.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 5)
  have hp34 := hp.mono le_rfl (by omega : 4 ≤ 5)
  have hn34 := hn.mono le_rfl (by omega : 4 ≤ 5)
  have hφ34 := hφ.mono le_rfl (by omega : 4 ≤ 5)
  obtain ⟨hf_h, hfh_pos, _, _, hfac⟩ := exists_factor_bounds hL hT hsol hp12 hn12 hφ12
  obtain ⟨hb_h, hbh_pos, B₂, hB₂, href_bd⟩ := exists_ref_h2_inf_bounds hL hT hsol hp12 hn12 hφ12
  obtain ⟨ht_h, hth_pos, Ctr, hCtr, htrunc⟩ := lemma_local_truncation hL hT hsol hp34 hn34 hφ34
  obtain ⟨ht1_h, hth1_pos, Ctr1, hCtr1, htrunc1⟩ :=
    lemma_local_truncation_h1_step0 hL hT hsol hp hn hφ
  set K : ℝ := 4 * (L ^ 2 + 1) * (1536 * (B₂ + 1) ^ 2 * (L + 1) ^ 2 + 1)
  have hK : 0 < K := by positivity
  set C₁ : ℝ := 3 * (L ^ 2 + 1) * Ctr ^ 2
  set C₂ : ℝ := 8 * Ctr1 ^ 2 + 48 * B₂ ^ 2 * (L + 1) ^ 2 * Ctr ^ 2
  set C₄ : ℝ := C₂ + 3 * K * T * Ctr ^ 2
  set C : ℝ := max (2 * K) (max (C₁ + 1) ((3 * (L ^ 2 + 1) + 1) * C₄ + 3 * (L ^ 2 + 1) * Ctr ^ 2))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * K) (le_max_left _ _)
  have hC_ge_comb : (3 * (L ^ 2 + 1) + 1) * C₄ + 3 * (L ^ 2 + 1) * Ctr ^ 2 ≤ C :=
    (le_max_right (C₁ + 1) _).trans (le_max_right (2 * K) _)
  set M_ind : ℝ := 4 * Real.sqrt (C * Real.exp (C * T)) * (C₀ ^ 2 + 1)
  refine ⟨B₂, hB₂, 1, zero_lt_one,
    min (min hf_h hb_h) (min (min ht_h ht1_h) (1 / M_ind)),
    lt_min (lt_min hfh_pos hbh_pos) (lt_min (lt_min hth_pos hth1_pos) (by positivity)),
    C, hC, fun N _ τ hτ hτ1 hhlt hcfl ↦ ?_⟩
  set h := meshSize L N; set S := errH1SumSq aₗ bₗ L N τ p n
  set ePhi := errH1Phi aₗ bₗ L N τ p n φ
  have hhf : h < hf_h := (hhlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hhb : h < hb_h := (hhlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hht : h < ht_h :=
    ((hhlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hht1 : h < ht1_h :=
    ((hhlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hhM : h < 1 / M_ind := (hhlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hfacN := hfac N hhf; have htrN := htrunc N hht τ hτ
  have h0I : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hp0 := (hfacN.2.1 0 h0I).1; have hn0 := (hfacN.2.1 0 h0I).2.1
  have href_k : ∀ j : ℕ, (j : ℝ) * τ ≤ T →
      lInfNorm N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) +
        gradLInfNorm L N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) +
        lInfNorm N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) +
        gradLInfNorm L N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) +
        gradLInfNorm L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)) +
        lInfNorm N (diffFwdX L N (diffBwdX L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)))) +
        lInfNorm N (diffFwdY L N (diffBwdY L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)))) ≤ B₂ :=
    fun j hj ↦ href_bd N hhb ((j : ℝ) * τ) ⟨by positivity, hj⟩
  have hadm_k : ∀ j : ℕ, (j : ℝ) * τ ≤ T →
      refP aₗ bₗ L N p n ((j : ℝ) * τ) ∈ AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)) ∧
      refN aₗ bₗ L N p n ((j : ℝ) * τ) ∈ AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)) :=
    fun j hj ↦ by
      have ht : (j : ℝ) * τ ∈ Set.Icc 0 T := ⟨by positivity, hj⟩; have hft := hfacN.2.1 _ ht
      exact ⟨⟨refP_nonneg hft.2.2.1 (fun q ↦ (hsol.1 _ ht q).1), refP_mass hft.1.ne'⟩,
        ⟨refN_nonneg hft.2.2.2.1 (fun q ↦ (hsol.1 _ ht q).2), refN_mass hft.2.1.ne'⟩⟩
  have hSnn : ∀ i, 0 ≤ S i := fun i ↦ by dsimp only [S]; rw [errH1SumSq_def]; positivity
  have hS0 : S 0 = 0 := by
    dsimp only [S]; rw [errH1SumSq_def, errH1P_zero hp0.ne', errH1PTilde_zero hp0.ne',
      errH1N_zero hn0.ne', errH1NTilde_zero hn0.ne']; simp
  have hphi0_sq : gradH1Norm L N (ePhi 0) ^ 2 ≤ (L ^ 2 + 1) * Ctr ^ 2 * h ^ 4 := by
    have h1 := errH1_phi_gradH1_bound (τ := τ) (φ := φ) hL hp0 hn0 0
    rw [errH1P_zero hp0.ne', errH1N_zero hn0.ne', l2Norm_zero, zero_add, zero_add] at h1
    have hsq := pow_le_pow_left₀ (gradH1Norm_nonneg L N _)
      (h1.trans (mul_le_mul_of_nonneg_left (htrN.1 0 (by simp [hT.le])) (Real.sqrt_nonneg _))) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith [show (Ctr * h ^ 2) ^ 2 = Ctr ^ 2 * h ^ 4 by ring]
  have hS1_le : ((1 : ℕ) : ℝ) * τ ≤ T → S 1 ≤ C₂ * (τ ^ 2 + h ^ 2) ^ 2 := fun h1T ↦
    step1_h1_sumSq_bound hL hτ hτ1 hp0 hn0 (href_bd N hhb 0 h0I) (hadm_k 1 h1T)
      (by simpa using htrN.1 0 (by simp [hT.le]))
      (htrunc1 N hht1 τ hτ (by simpa using h1T))
  have hC24 : C₂ ≤ C₄ := by dsimp only [C₄]; linarith [show 0 ≤ 3 * K * T * Ctr ^ 2 by positivity]
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmT; rcases m with _ | _ | r
    · have herr0 : S 0 + gradH1Norm L N (ePhi 0) ^ 2 ≤
          C * Real.exp (C * (0 : ℕ) * τ) * (τ ^ 2 + h ^ 2) ^ 2 := by
        rw [hS0, zero_add, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
        have hC1_le : (L ^ 2 + 1) * Ctr ^ 2 ≤ C := by
          have := (le_max_left (C₁ + 1)
            ((3 * (L ^ 2 + 1) + 1) * C₄ + 3 * (L ^ 2 + 1) * Ctr ^ 2)).trans (le_max_right (2 * K) _)
          dsimp only [C₁] at this; linarith [show 0 ≤ (L ^ 2 + 1) * Ctr ^ 2 by positivity]
        exact hphi0_sq.trans (mul_le_mul hC1_le (pow4_le_sq_add_sq' τ h) (by positivity) hC.le)
      exact ⟨w1Inf_bound_from_h1_err hL hC hτ hcfl hhM hmT (href_k 0 hmT) herr0, herr0⟩
    · have hS1_exp : S 1 ≤ C₄ * Real.exp (C * ((1 : ℕ) : ℝ) * τ) * (τ ^ 2 + h ^ 2) ^ 2 := by
        linarith [hS1_le hmT, mul_le_mul_of_nonneg_right hC24 (sq_nonneg (τ ^ 2 + h ^ 2)),
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.one_le_exp (by positivity : 0 ≤ C * ((1 : ℕ) : ℝ) * τ))
            (show 0 ≤ C₄ by positivity)) (sq_nonneg (τ ^ 2 + h ^ 2))]
      have herr1 := combine_phi_h1_err_sq hL hτ.le hC hC_ge_comb hp0 hn0 (htrN.1 1 hmT) hS1_exp
      exact ⟨w1Inf_bound_from_h1_err hL hC hτ hcfl hhM hmT (href_k 1 hmT) herr1, herr1⟩
    · have hleT : ∀ j ≤ r + 2, (j : ℝ) * τ ≤ T := fun j hj ↦
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hτ.le).trans hmT
      have hS1 := hS1_le (hleT 1 (by omega))
      have hstep_l : ∀ l : ℕ, 1 ≤ l → l ≤ r + 1 →
          S (l + 1) - S l ≤ 3 * K * τ * Ctr ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 +
            K * τ * (S l + S (l - 1)) := fun l hl1 hlM ↦ by
        have hl1T := hleT (l + 1) (by omega); have hlT := hleT l (by omega)
        have hlmT := hleT (l - 1) (by omega)
        have hft_l := hfacN.2.1 ((l : ℝ) * τ) ⟨by positivity, hlT⟩
        have hft_l1 := hfacN.2.1 (((l + 1 : ℕ) : ℝ) * τ) ⟨by positivity, hl1T⟩
        exact errH1SumSq_step_growth hL hτ hB₂ hp0 hn0 hl1 hft_l.1.ne' hft_l1.1.ne'
          hft_l.2.1.ne' hft_l1.2.1.ne' (hadm_k l hlT).1 (hadm_k l hlT).2
          (hadm_k (l + 1) hl1T).1 (hadm_k (l + 1) hl1T).2
          (fun j hj ↦ hj.elim (fun e ↦ e ▸ href_k (l - 1) hlmT) (fun e ↦ e ▸ href_k l hlT))
          (fun j hj ↦ hj.elim (fun e ↦ e ▸ (ih (l - 1) (by omega) hlmT).1)
            (fun e ↦ e ▸ (ih l (by omega) hlT).1))
          (htrN.2.2 l hl1 hl1T) (htrN.1 l hlT) (htrN.1 (l - 1) hlmT)
      have hgron_hyp : ∀ j ≤ r + 2,
          S j ≤ C₄ * (τ ^ 2 + h ^ 2) ^ 2 + (2 * K * τ) * ∑ i ∈ Finset.range j, S i := by
        intro j hj; rcases j with _ | _ | q
        · rw [hS0, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]; positivity
        · linarith [mul_le_mul_of_nonneg_right hC24 (sq_nonneg (τ ^ 2 + h ^ 2)),
            mul_nonneg (show 0 ≤ 2 * K * τ by positivity)
              (Finset.sum_nonneg (s := Finset.range 1) fun i _ ↦ hSnn i)]
        · have htel := telescope_gronwall_sum' (S := S)
            (A := 3 * K * τ * Ctr ^ 2 * (τ ^ 2 + h ^ 2) ^ 2) (β := K * τ) (r := q + 1)
            (fun i _ ↦ hSnn i) (by positivity)
            (fun l hl1 hlq ↦ hstep_l l hl1 (hlq.trans (by omega)))
          dsimp only [C₄]; linarith [mul_le_mul_of_nonneg_right (hleT (q + 1) (by omega))
            (show 0 ≤ 3 * K * Ctr ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 by positivity)]
      have hS_gron := discrete_gronwall_exp (u := S) (A := C₄ * (τ ^ 2 + h ^ 2) ^ 2)
        (B := 2 * K * τ) (j := r + 2) (by positivity) (by positivity) hgron_hyp
      have hexp_mon : Real.exp (2 * K * τ * ((r + 2 : ℕ) : ℝ)) ≤
          Real.exp (C * ((r + 2 : ℕ) : ℝ) * τ) := Real.exp_le_exp.mpr <| by
        linarith [mul_le_mul_of_nonneg_right (le_max_left (2 * K) _ : 2 * K ≤ C)
          (show 0 ≤ ((r + 2 : ℕ) : ℝ) * τ by positivity)]
      have hS_exp :
          S (r + 2) ≤ C₄ * Real.exp (C * ((r + 2 : ℕ) : ℝ) * τ) * (τ ^ 2 + h ^ 2) ^ 2 := by
        linarith [hS_gron.trans
          (mul_le_mul_of_nonneg_left hexp_mon (by positivity : 0 ≤ C₄ * (τ ^ 2 + h ^ 2) ^ 2))]
      have herr_r2 := combine_phi_h1_err_sq hL hτ.le hC hC_ge_comb hp0 hn0
        (htrN.1 (r + 2) hmT) hS_exp
      exact ⟨w1Inf_bound_from_h1_err hL hC hτ hcfl hhM hmT (href_k (r + 2) hmT) herr_r2, herr_r2⟩

/-- **Section 4 Theorem 4.4**: Second-order discrete $H^1$ convergence of the CNFDP2 scheme for
ion concentrations and discrete vector $H^1$ convergence for the electric potential under
$C^3([0, T]; C^5_p(\Omega))$ regularity and the mild CFL condition $\tau \le C_0 h$. -/
theorem theorem_main_h1_convergence {aₗ bₗ L T C₀ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hC₀ : 0 < C₀) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 5 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 5 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 5 φ) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize L N < h₀ → τ ≤ C₀ * meshSize L N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ T →
        let seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
        h1Norm L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ)) - (seq k).p) +
          h1Norm L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ)) - (seq k).n) +
          gradH1Norm L N (interpGrid aₗ bₗ L N (φ ((k : ℝ) * τ)) - (seq k).phi) ≤
          C * (τ ^ 2 + (meshSize L N) ^ 2) := by
  obtain ⟨_, _, τ₀, hτ₀, h₁, hh₁, Cind, hCind, hind⟩ :=
    theorem_h1_induction hL hT hC₀ hsol hp hn hφ
  obtain ⟨h₂, hh₂, Cunb, hCunb, hunb⟩ := exists_ref_sub_interp_h1_bounds hL hT hsol
    (hp.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 5))
    (hn.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 5))
    (hφ.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 5))
  set S_ind := Real.sqrt (Cind * Real.exp (Cind * T))
  refine ⟨τ₀, hτ₀, min h₁ h₂, lt_min hh₁ hh₂, 3 * S_ind + Cunb, by positivity,
    fun N _ τ hτ hτlt hhlt hcfl k hkT ↦ ?_⟩
  set h := meshSize L N; set tk := (k : ℝ) * τ
  set seq := cnfdp2Seq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  have hh1 : h < h₁ := hhlt.trans_le (min_le_left _ _)
  have hh2 : h < h₂ := hhlt.trans_le (min_le_right _ _)
  have herr_k := (hind N τ hτ hτlt hh1 hcfl k hkT).2
  have herrT : errH1SumSq aₗ bₗ L N τ p n k +
      gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) ^ 2 ≤
      (S_ind * (τ ^ 2 + h ^ 2)) ^ 2 := by
    dsimp only [S_ind]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact herr_k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hkT hCind.le])) hCind.le)
      (sq_nonneg _))
  rcases errH1_components_le_of_sumSq (by positivity) herrT with ⟨hep, hen, _, _, hephi⟩
  have hP_tri : h1Norm L N (interpGrid aₗ bₗ L N (p tk) - (seq k).p) ≤
      h1Norm L N (errH1P aₗ bₗ L N τ p n k) +
        h1Norm L N (refP aₗ bₗ L N p n tk - interpGrid aₗ bₗ L N (p tk)) := by
    rw [show interpGrid aₗ bₗ L N (p tk) - (seq k).p =
        errH1P aₗ bₗ L N τ p n k - (refP aₗ bₗ L N p n tk - interpGrid aₗ bₗ L N (p tk)) by
      rw [errH1P_def]; ext q; simp only [Pi.sub_apply]; ring]
    exact h1Norm_sub_le L N _ _
  have hN_tri : h1Norm L N (interpGrid aₗ bₗ L N (n tk) - (seq k).n) ≤
      h1Norm L N (errH1N aₗ bₗ L N τ p n k) +
        h1Norm L N (refN aₗ bₗ L N p n tk - interpGrid aₗ bₗ L N (n tk)) := by
    rw [show interpGrid aₗ bₗ L N (n tk) - (seq k).n =
        errH1N aₗ bₗ L N τ p n k - (refN aₗ bₗ L N p n tk - interpGrid aₗ bₗ L N (n tk)) by
      rw [errH1N_def]; ext q; simp only [Pi.sub_apply]; ring]
    exact h1Norm_sub_le L N _ _
  have hPhi_eq : gradH1Norm L N (interpGrid aₗ bₗ L N (φ tk) - (seq k).phi) =
      gradH1Norm L N (errH1Phi aₗ bₗ L N τ p n φ k) := by
    rw [errH1Phi_def, gradH1Norm_refPhi_sub_eq]
  have hunb_k := hunb N hh2 tk ⟨by positivity, hkT⟩
  have hh_le : h ^ 2 ≤ τ ^ 2 + h ^ 2 := le_add_of_nonneg_left (sq_nonneg τ)
  dsimp only
  linarith [mul_le_mul_of_nonneg_left hh_le hCunb.le]

end MainTheoremH1

end Papers.arxiv_2403_04291
