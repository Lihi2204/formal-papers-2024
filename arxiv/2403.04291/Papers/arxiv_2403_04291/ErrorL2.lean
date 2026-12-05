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
public import Papers.arxiv_2403_04291.SchemeL2

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete $L^2$ Error Analysis of the CNFDP Scheme (Section 3)

Section 3 error analysis for CNFDP (`arXiv:2403.04291`): biased error functions
(`\eqref{eq:error}`), nonlinear terms (`\eqref{eq:non}`), discrete error equations
(`\eqref{eq:k1}`–`\eqref{eq:k3}`, `\eqref{Errfunsec}`, `\eqref{eq:phik}`), Lemma 3.3, Lemma 3.4,
Theorem 3.1 (`\label{thm:main}`,
`\eqref{eq:ind:1}`–`\eqref{eq:ind:2}`), and Remark 3.5.
Source discrepancies: None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2403_04291

/-! ### 1. Biased Error Functions, Nonlinear Terms, and Discrete Error Equations -/

section ErrorDefs

variable (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ) (p n φ : ℝ → ℝ × ℝ → ℝ)

/-- Biased positive-ion error $e_p^k = p_h(t_k) - p_h^k$ (`\eqref{eq:error}`). -/
noncomputable def errL2P (k : ℕ) : GridFun N :=
  refP aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).p
/-- Biased predictor positive-ion error $\tilde{e}_p^k = p_h(t_k) - \tilde{p}_h^k$
(`\eqref{eq:error}`). -/
noncomputable def errL2PTilde (k : ℕ) : GridFun N :=
  refP aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).pTilde
/-- Biased negative-ion error $e_n^k = n_h(t_k) - n_h^k$ (`\eqref{eq:error}`). -/
noncomputable def errL2N (k : ℕ) : GridFun N :=
  refN aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).n
/-- Biased predictor negative-ion error $\tilde{e}_n^k = n_h(t_k) - \tilde{n}_h^k$
(`\eqref{eq:error}`). -/
noncomputable def errL2NTilde (k : ℕ) : GridFun N :=
  refN aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).nTilde
/-- Biased electric-potential error $e_\phi^k = \phi_h(t_k) - \phi_h^k$ (`\eqref{eq:error}`). -/
noncomputable def errL2Phi (k : ℕ) : GridFun N :=
  refPhi aₗ bₗ L N φ ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).phi
/-- Nonlinear positive-ion error term $T_1^k$ (`\eqref{eq:non}`). -/
noncomputable def nonlinL2T1 (k : ℕ) : GridFun N :=
  let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  divAvgGrad L N (extrapGrid (refP aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
      (refP aₗ bₗ L N p n ((k : ℝ) * τ)))
    (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ)) (refPhi aₗ bₗ L N φ ((k : ℝ) * τ))) -
    divAvgGrad L N (extrapGrid (seq (k - 1)).p (seq k).p)
      (extrapGrid (seq (k - 1)).phi (seq k).phi)
/-- Nonlinear negative-ion error term $T_2^k$ (`\eqref{eq:non}`). -/
noncomputable def nonlinL2T2 (k : ℕ) : GridFun N :=
  let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  divAvgGrad L N (extrapGrid (seq (k - 1)).n (seq k).n) (extrapGrid (seq (k - 1)).phi (seq k).phi) -
    divAvgGrad L N (extrapGrid (refN aₗ bₗ L N p n (((k - 1 : ℕ) : ℝ) * τ))
        (refN aₗ bₗ L N p n ((k : ℝ) * τ)))
      (extrapGrid (refPhi aₗ bₗ L N φ (((k - 1 : ℕ) : ℝ) * τ)) (refPhi aₗ bₗ L N φ ((k : ℝ) * τ)))

theorem errL2P_def (k : ℕ) : errL2P aₗ bₗ L N τ p n k = refP aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).p := rfl
theorem errL2PTilde_def (k : ℕ) : errL2PTilde aₗ bₗ L N τ p n k = refP aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).pTilde := rfl
theorem errL2N_def (k : ℕ) : errL2N aₗ bₗ L N τ p n k = refN aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).n := rfl
theorem errL2NTilde_def (k : ℕ) : errL2NTilde aₗ bₗ L N τ p n k = refN aₗ bₗ L N p n ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).nTilde := rfl
theorem errL2Phi_def (k : ℕ) : errL2Phi aₗ bₗ L N τ p n φ k = refPhi aₗ bₗ L N φ ((k : ℝ) * τ) -
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) k).phi := rfl

end ErrorDefs

section ErrorEquations

variable {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}

private lemma seq0_p_eq (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 0).p =
      refP aₗ bₗ L N p n 0 := by
  change (initMass aₗ bₗ L N (p 0) (n 0) / l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N)) •
      interpGrid aₗ bₗ L N (p 0) = (1 + epsP aₗ bₗ L N p n 0) • interpGrid aₗ bₗ L N (p 0)
  rw [one_add_epsP_eq hp0]
private lemma seq0_n_eq (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 0).n =
      refN aₗ bₗ L N p n 0 := by
  change (initMass aₗ bₗ L N (p 0) (n 0) / l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) •
      interpGrid aₗ bₗ L N (n 0) = (1 + epsN aₗ bₗ L N p n 0) • interpGrid aₗ bₗ L N (n 0)
  rw [one_add_epsN_eq hn0]

/-- Initial positive-ion error vanishes identically: $e_p^0 = 0$. -/
theorem errL2P_zero (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    errL2P aₗ bₗ L N τ p n 0 = 0 := by
  rw [errL2P_def, Nat.cast_zero, zero_mul, seq0_p_eq hp0, sub_self]
/-- Initial predictor positive-ion error vanishes identically: $\tilde{e}_p^0 = 0$. -/
theorem errL2PTilde_zero (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    errL2PTilde aₗ bₗ L N τ p n 0 = 0 := errL2P_zero hp0
/-- Initial negative-ion error vanishes identically: $e_n^0 = 0$. -/
theorem errL2N_zero (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    errL2N aₗ bₗ L N τ p n 0 = 0 := by
  rw [errL2N_def, Nat.cast_zero, zero_mul, seq0_n_eq hn0, sub_self]
/-- Initial predictor negative-ion error vanishes identically: $\tilde{e}_n^0 = 0$. -/
theorem errL2NTilde_zero (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    errL2NTilde aₗ bₗ L N τ p n 0 = 0 := errL2N_zero hn0

/-- Mean-zero property $\langle e_p^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errL2P_isMeanZero (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N)) (k : ℕ)
    (hpk : l2Inner L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errL2P aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errL2P_def, l2Inner_sub_left, refP_mass hpk,
    cnfdpSeq_p_mass hL hp0 k]; exact sub_self _
/-- Mean-zero property $\langle \tilde{e}_p^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errL2PTilde_isMeanZero (hL : 0 < L) (hτ : 0 < τ)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N)) (k : ℕ)
    (hpk : l2Inner L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errL2PTilde aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errL2PTilde_def, l2Inner_sub_left, refP_mass hpk,
    cnfdpSeq_pTilde_mass hL hτ hp0 k]; exact sub_self _
/-- Mean-zero property $\langle e_n^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errL2N_isMeanZero (hL : 0 < L)
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ)
    (hnk : l2Inner L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errL2N aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errL2N_def, l2Inner_sub_left, refN_mass hnk,
    cnfdpSeq_n_mass hL hn0 k]; exact sub_self _
/-- Mean-zero property $\langle \tilde{e}_n^k, 1 \rangle = 0$ for all $k \ge 0$. -/
theorem errL2NTilde_isMeanZero (hL : 0 < L) (hτ : 0 < τ)
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ)
    (hnk : l2Inner L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ))) (constOne N) ≠ 0) :
    IsMeanZero (errL2NTilde aₗ bₗ L N τ p n k) := by
  rw [isMeanZero_iff_l2Inner_constOne hL, errL2NTilde_def, l2Inner_sub_left, refN_mass hnk,
    cnfdpSeq_nTilde_mass hL hτ hn0 k]; exact sub_self _
/-- Mean-zero property $e_\phi^k \in X_0$ for all $k \ge 0$. -/
theorem errL2Phi_isMeanZero (hL : 0 < L) (k : ℕ) : IsMeanZero (errL2Phi aₗ bₗ L N τ p n φ k) :=
  isMeanZero_sub (refPhi_isMeanZero hL φ _) (cnfdpSeq_phi_isMeanZero L N τ _ _ k)

/-- Discrete Poisson error equation (`\eqref{eq:k3}` and `\eqref{Errfunsec}`):
$-\Delta_h e_\phi^k = e_p^k - e_n^k + R_\phi^k$ for all $k \ge 0$. -/
theorem errL2_poisson_eq (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ) :
    -laplacianH L N (errL2Phi aₗ bₗ L N τ p n φ k) = errL2P aₗ bₗ L N τ p n k -
      errL2N aₗ bₗ L N τ p n k + truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ) := by
  have hseq := cnfdpSeq_poisson_eq (τ := τ) hL hp0 hn0 k
  have htr : truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ) = -laplacianH L N
      (refPhi aₗ bₗ L N φ ((k : ℝ) * τ)) - refP aₗ bₗ L N p n ((k : ℝ) * τ) +
      refN aₗ bₗ L N p n ((k : ℝ) * τ) := rfl
  rw [errL2Phi_def, laplacianH_sub, errL2P_def, errL2N_def, htr]
  ext q; have hq := congrFun hseq q
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply] at hq ⊢; linarith

/-- Discrete elliptic gradient estimate `\eqref{eq:phik}`:
$\|\nabla_h^- e_\phi^k\| \le L (\|e_p^k\| + \|e_n^k\| + \|R_\phi^k\|)$ for all $k \ge 0$. -/
theorem errL2_phi_grad_bound (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ) :
    gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) ≤
      L * (l2Norm L N (errL2P aₗ bₗ L N τ p n k) + l2Norm L N (errL2N aₗ bₗ L N τ p n k) +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ))) := by
  refine (gradL2Norm_le_of_neg_laplacianH hL (errL2Phi_isMeanZero hL k)
    (errL2_poisson_eq (aₗ := aₗ) (bₗ := bₗ) (τ := τ) (p := p) (n := n) (φ := φ)
      hL hp0 hn0 k)).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  linarith [l2Norm_add_le L N (errL2P aₗ bₗ L N τ p n k - errL2N aₗ bₗ L N τ p n k)
      (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)),
    l2Norm_sub_le L N (errL2P aₗ bₗ L N τ p n k) (errL2N aₗ bₗ L N τ p n k)]

private lemma errL2_step0_signed_eq {σ : ℝ} {r1 r0 s1 phiR phiS : GridFun N}
    (hstep : τ⁻¹ • (s1 - r0) = laplacianH L N s1 + σ • divAvgGrad L N r0 phiS) :
    τ⁻¹ • ((r1 - s1) - (r0 - r0)) = laplacianH L N (r1 - s1) +
      σ • divAvgGrad L N r0 (phiR - phiS) +
      (τ⁻¹ • (r1 - r0) - laplacianH L N r1 - σ • divAvgGrad L N r0 phiR) := by
  rw [laplacianH_sub, divAvgGrad_sub_right]; ext q; have hq := congrFun hstep q
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hq ⊢; linarith

/-- First-step positive-ion error equation `\eqref{eq:k1}` ($k = 0 \to 1$). -/
theorem errL2_step0_p_eq (hτ : 0 < τ)
    (hp0 : l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N) ≠ 0) :
    τ⁻¹ • (errL2PTilde aₗ bₗ L N τ p n 1 - errL2P aₗ bₗ L N τ p n 0) =
      laplacianH L N (errL2PTilde aₗ bₗ L N τ p n 1) +
        divAvgGrad L N (refP aₗ bₗ L N p n 0) (errL2Phi aₗ bₗ L N τ p n φ 0) +
        truncP0 aₗ bₗ L N τ p n φ := by
  have hstep := cnfdpSeq_step0_p_eq L N (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) hτ
  rw [seq0_p_eq hp0, ← one_smul ℝ (divAvgGrad L N _ _)] at hstep
  rw [errL2PTilde_def, errL2P_def, errL2Phi_def, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
    seq0_p_eq hp0]
  have h := errL2_step0_signed_eq (σ := 1) (r1 := refP aₗ bₗ L N p n τ)
    (phiR := refPhi aₗ bₗ L N φ 0) hstep
  simp only [one_smul] at h; exact h

/-- First-step negative-ion error equation `\eqref{eq:k2}` ($k = 0 \to 1$). -/
theorem errL2_step0_n_eq (hτ : 0 < τ)
    (hn0 : l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N) ≠ 0) :
    τ⁻¹ • (errL2NTilde aₗ bₗ L N τ p n 1 - errL2N aₗ bₗ L N τ p n 0) =
      laplacianH L N (errL2NTilde aₗ bₗ L N τ p n 1) -
        divAvgGrad L N (refN aₗ bₗ L N p n 0) (errL2Phi aₗ bₗ L N τ p n φ 0) +
        truncN0 aₗ bₗ L N τ p n φ := by
  have hstep := cnfdpSeq_step0_n_eq L N (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) hτ
  rw [seq0_n_eq hn0] at hstep
  have hstep' : τ⁻¹ • ((cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
      1).nTilde - refN aₗ bₗ L N p n 0) = laplacianH L N (cnfdpSeq L N τ
      (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 1).nTilde +
      (-1 : ℝ) • divAvgGrad L N (refN aₗ bₗ L N p n 0)
        (cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) 0).phi := by
    rw [hstep, neg_one_smul, sub_eq_add_neg]
  rw [errL2NTilde_def, errL2N_def, errL2Phi_def, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
    seq0_n_eq hn0]
  have h := errL2_step0_signed_eq (σ := -1) (r1 := refN aₗ bₗ L N p n τ)
    (phiR := refPhi aₗ bₗ L N φ 0) hstep'
  simp only [neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h; exact h

private lemma errL2_step_signed_eq {σ : ℝ} {rN rC sN sC dR dS : GridFun N}
    (hstep : τ⁻¹ • (sN - sC) = (1 / 2 : ℝ) • laplacianH L N (sN + sC) + σ • dS) :
    τ⁻¹ • ((rN - sN) - (rC - sC)) = (1 / 2 : ℝ) • laplacianH L N ((rN - sN) + (rC - sC)) +
      σ • (dR - dS) + (τ⁻¹ • (rN - rC) - (1 / 2 : ℝ) • laplacianH L N (rN + rC) - σ • dR) := by
  have hlap : laplacianH L N ((rN - sN) + (rC - sC)) =
      laplacianH L N (rN + rC) - laplacianH L N (sN + sC) := by
    rw [← laplacianH_sub]; congr 1; ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hlap]; ext q; have hq := congrFun hstep q
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hq ⊢; linarith

/-- General-step positive-ion error equation (`\eqref{Errfunsec}`, $k \ge 1$). -/
theorem errL2_step_p_eq (hτ : 0 < τ) {k : ℕ} (hk : 1 ≤ k) :
    τ⁻¹ • (errL2PTilde aₗ bₗ L N τ p n (k + 1) - errL2P aₗ bₗ L N τ p n k) =
      (1 / 2 : ℝ) • laplacianH L N
          (errL2PTilde aₗ bₗ L N τ p n (k + 1) + errL2P aₗ bₗ L N τ p n k) +
        nonlinL2T1 aₗ bₗ L N τ p n φ k + truncP aₗ bₗ L N τ p n φ k := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  have hstep :=
    cnfdpSeq_step_p_eq L N (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) hτ m
  rw [← one_smul ℝ (divAvgGrad L N _ _)] at hstep
  have h := errL2_step_signed_eq (σ := 1)
    (rN := refP aₗ bₗ L N p n (((m + 2 : ℕ) : ℝ) * τ))
    (rC := refP aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ))
    (dR := divAvgGrad L N (extrapGrid (refP aₗ bₗ L N p n ((m : ℝ) * τ))
        (refP aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ)))
      (extrapGrid (refPhi aₗ bₗ L N φ ((m : ℝ) * τ))
        (refPhi aₗ bₗ L N φ (((m + 1 : ℕ) : ℝ) * τ)))) hstep
  simp only [one_smul] at h; exact h

/-- General-step negative-ion error equation (`\eqref{Errfunsec}`, $k \ge 1$). -/
theorem errL2_step_n_eq (hτ : 0 < τ) {k : ℕ} (hk : 1 ≤ k) :
    τ⁻¹ • (errL2NTilde aₗ bₗ L N τ p n (k + 1) - errL2N aₗ bₗ L N τ p n k) =
      (1 / 2 : ℝ) • laplacianH L N
          (errL2NTilde aₗ bₗ L N τ p n (k + 1) + errL2N aₗ bₗ L N τ p n k) +
        nonlinL2T2 aₗ bₗ L N τ p n φ k + truncN aₗ bₗ L N τ p n φ k := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  have hstep :=
    cnfdpSeq_step_n_eq L N (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0)) hτ m
  set seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  have hstep' : τ⁻¹ • ((seq (m + 2)).nTilde - (seq (m + 1)).n) =
      (1 / 2 : ℝ) • laplacianH L N ((seq (m + 2)).nTilde + (seq (m + 1)).n) +
        (-1 : ℝ) • divAvgGrad L N (extrapGrid (seq m).n (seq (m + 1)).n)
          (extrapGrid (seq m).phi (seq (m + 1)).phi) := by
    rw [hstep, neg_one_smul, sub_eq_add_neg]; rfl
  have h := errL2_step_signed_eq (σ := -1)
    (rN := refN aₗ bₗ L N p n (((m + 2 : ℕ) : ℝ) * τ))
    (rC := refN aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ))
    (dR := divAvgGrad L N (extrapGrid (refN aₗ bₗ L N p n ((m : ℝ) * τ))
        (refN aₗ bₗ L N p n (((m + 1 : ℕ) : ℝ) * τ)))
      (extrapGrid (refPhi aₗ bₗ L N φ ((m : ℝ) * τ))
        (refPhi aₗ bₗ L N φ (((m + 1 : ℕ) : ℝ) * τ)))) hstep'
  simp only [neg_one_smul, neg_sub, sub_neg_eq_add] at h; exact h

end ErrorEquations

/-! ### 2. Lemma 3.3: Discrete $L^2$ Projection Error Contraction -/

section Lemma33

/-- **Lemma 3.3**: Discrete $L^2$ projection error contraction for all $k \ge 0$:
$\|e_p^k\|^2 + \|e_p^k - \tilde{e}_p^k\|^2 \le \|\tilde{e}_p^k\|^2$ and
$\|e_n^k\|^2 + \|e_n^k - \tilde{e}_n^k\|^2 \le \|\tilde{e}_n^k\|^2$. -/
theorem lemma_l2_projection_error_contraction {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ}
    {p n : ℝ → ℝ × ℝ → ℝ} (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (k : ℕ)
    (hpref : refP aₗ bₗ L N p n ((k : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (hnref : refN aₗ bₗ L N p n ((k : ℝ) * τ) ∈
      AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0))) :
    (l2Norm L N (errL2P aₗ bₗ L N τ p n k) ^ 2 +
        l2Norm L N (errL2P aₗ bₗ L N τ p n k - errL2PTilde aₗ bₗ L N τ p n k) ^ 2 ≤
      l2Norm L N (errL2PTilde aₗ bₗ L N τ p n k) ^ 2) ∧
    (l2Norm L N (errL2N aₗ bₗ L N τ p n k) ^ 2 +
        l2Norm L N (errL2N aₗ bₗ L N τ p n k - errL2NTilde aₗ bₗ L N τ p n k) ^ 2 ≤
      l2Norm L N (errL2NTilde aₗ bₗ L N τ p n k) ^ 2) := by
  rcases k with _ | m
  · rw [errL2P_zero hp0.ne', errL2PTilde_zero hp0.ne', errL2N_zero hn0.ne',
      errL2NTilde_zero hn0.ne']; simp
  · have hM := cnfdpInitMass_pos hp0 hn0
    exact ⟨by rw [errL2P_def, errL2PTilde_def, cnfdpSeq_succ_p]
              exact l2Proj_error_contraction hL hM _ hpref,
           by rw [errL2N_def, errL2NTilde_def, cnfdpSeq_succ_n]
              exact l2Proj_error_contraction hL hM _ hnref⟩

end Lemma33

/-! ### 3. Lemma 3.4: Nonlinear Error Estimates -/

section Lemma34

variable {L : ℝ} {N : ℕ} [NeZero N]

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

private lemma abs_divAvgGrad_inner_le {w u f : GridFun N} {Mx My : ℝ}
    (hx : l2Norm L N (fun q ↦ avgX w q * diffBwdX L N u q) ≤ Mx)
    (hy : l2Norm L N (fun q ↦ avgY w q * diffBwdY L N u q) ≤ My) :
    |l2Inner L N (divAvgGrad L N w u) f| ≤
      Mx * l2Norm L N (diffBwdX L N f) + My * l2Norm L N (diffBwdY L N f) := by
  rw [show l2Inner L N (divAvgGrad L N w u) f =
      -(l2Inner L N (fun q ↦ avgX w q * diffBwdX L N u q) (diffBwdX L N f) +
        l2Inner L N (fun q ↦ avgY w q * diffBwdY L N u q) (diffBwdY L N f)) by
      linarith [summation_by_parts_divAvgGrad L N w u f], abs_neg]
  exact (abs_add_le _ _).trans <| add_le_add
    ((abs_l2Inner_le L N _ _).trans (mul_le_mul_of_nonneg_right hx (l2Norm_nonneg L N _)))
    ((abs_l2Inner_le L N _ _).trans (mul_le_mul_of_nonneg_right hy (l2Norm_nonneg L N _)))

private lemma abs_l2Inner_divAvgGrad_le_lInf_left (w u f : GridFun N) :
    |l2Inner L N (divAvgGrad L N w u) f| ≤ lInfNorm N w * gradL2Norm L N u * gradL2Norm L N f := by
  set ux := l2Norm L N (diffBwdX L N u); set uy := l2Norm L N (diffBwdY L N u)
  set fx := l2Norm L N (diffBwdX L N f); set fy := l2Norm L N (diffBwdY L N f)
  have hbd := abs_divAvgGrad_inner_le (L := L) (w := w) (u := u) (f := f)
    (l2Norm_mul_le_of_bound (avgX w) (diffBwdX L N u) (lInfNorm_nonneg N w)
      fun q ↦ (abs_apply_le_lInfNorm N (avgX w) q).trans (lInfNorm_avgX_le N w))
    (l2Norm_mul_le_of_bound (avgY w) (diffBwdY L N u) (lInfNorm_nonneg N w)
      fun q ↦ (abs_apply_le_lInfNorm N (avgY w) q).trans (lInfNorm_avgY_le N w))
  have hcs2 : ux * fx + uy * fy ≤ gradL2Norm L N u * gradL2Norm L N f := by
    have hsq : (ux * fx + uy * fy) ^ 2 ≤ (gradL2Norm L N u * gradL2Norm L N f) ^ 2 := by
      rw [mul_pow, gradL2Norm_sq, gradL2Norm_sq, gradL2Inner_def, gradL2Inner_def,
        ← l2Norm_sq, ← l2Norm_sq, ← l2Norm_sq, ← l2Norm_sq]
      nlinarith [sq_nonneg (ux * fy - uy * fx)]
    nlinarith [l2Norm_nonneg L N (diffBwdX L N u), l2Norm_nonneg L N (diffBwdX L N f),
      l2Norm_nonneg L N (diffBwdY L N u), l2Norm_nonneg L N (diffBwdY L N f),
      mul_nonneg (gradL2Norm_nonneg L N u) (gradL2Norm_nonneg L N f)]
  exact hbd.trans (by linarith [mul_le_mul_of_nonneg_left hcs2 (lInfNorm_nonneg N w)])

private lemma abs_l2Inner_divAvgGrad_le_gradLInf_right (w u f : GridFun N) :
    |l2Inner L N (divAvgGrad L N w u) f| ≤
      Real.sqrt 2 * l2Norm L N w * gradLInfNorm L N u * gradL2Norm L N f := by
  have hmul : ∀ (d a : GridFun N), (∀ q, |d q| ≤ gradLInfNorm L N u) → l2Norm L N a ≤ l2Norm L N w →
      l2Norm L N (fun q ↦ a q * d q) ≤ gradLInfNorm L N u * l2Norm L N w := fun d a hd ha ↦ by
    rw [show (fun q ↦ a q * d q) = fun q ↦ d q * a q from funext fun _ ↦ mul_comm _ _]
    exact (l2Norm_mul_le_of_bound d a (gradLInfNorm_nonneg L N u) hd).trans
      (mul_le_mul_of_nonneg_left ha (gradLInfNorm_nonneg L N u))
  have hbd := abs_divAvgGrad_inner_le (L := L) (w := w) (u := u) (f := f)
    (hmul _ _ (abs_diffBwdX_le_gradLInfNorm L N u) (l2Norm_avgX_le L N w))
    (hmul _ _ (abs_diffBwdY_le_gradLInfNorm L N u) (l2Norm_avgY_le L N w))
  have hsum : l2Norm L N (diffBwdX L N f) + l2Norm L N (diffBwdY L N f) ≤
      Real.sqrt 2 * gradL2Norm L N f := by
    have hsq : (l2Norm L N (diffBwdX L N f) + l2Norm L N (diffBwdY L N f)) ^ 2 ≤
        (Real.sqrt 2 * gradL2Norm L N f) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), gradL2Norm_sq, gradL2Inner_def,
        ← l2Norm_sq, ← l2Norm_sq]
      nlinarith [sq_nonneg (l2Norm L N (diffBwdX L N f) - l2Norm L N (diffBwdY L N f))]
    nlinarith [l2Norm_nonneg L N (diffBwdX L N f), l2Norm_nonneg L N (diffBwdY L N f),
      mul_nonneg (Real.sqrt_nonneg 2) (gradL2Norm_nonneg L N f)]
  linarith [mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (gradLInfNorm_nonneg L N u) (l2Norm_nonneg L N w))]

private lemma abs_l2Inner_divAvgGrad_diff_le {B : ℝ} (hB : 0 < B)
    (w₁ w₂ v₁ v₂ W₁ W₂ V₁ V₂ f : GridFun N) (hw₁ : lInfNorm N w₁ ≤ B) (hw₂ : lInfNorm N w₂ ≤ B)
    (hV₁ : gradLInfNorm L N V₁ ≤ B + 1) (hV₂ : gradLInfNorm L N V₂ ≤ B + 1) :
    |l2Inner L N (divAvgGrad L N (extrapGrid w₁ w₂) (extrapGrid v₁ v₂) -
        divAvgGrad L N (extrapGrid W₁ W₂) (extrapGrid V₁ V₂)) f| ≤
      6 * (B + 1) * (l2Norm L N (w₂ - W₂) + l2Norm L N (w₁ - W₁) +
        gradL2Norm L N (v₂ - V₂) + gradL2Norm L N (v₁ - V₁)) * gradL2Norm L N f := by
  have hext : ∀ u v : GridFun N, extrapGrid u v = (3 / 2 : ℝ) • v - (1 / 2 : ℝ) • u :=
    fun _ _ ↦ rfl
  have hsub : ∀ a₁ a₂ b₁ b₂ : GridFun N,
      extrapGrid a₁ a₂ - extrapGrid b₁ b₂ = extrapGrid (a₁ - b₁) (a₂ - b₂) := fun _ _ _ _ ↦ by
    rw [hext, hext, hext]; ext q; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [show divAvgGrad L N (extrapGrid w₁ w₂) (extrapGrid v₁ v₂) -
      divAvgGrad L N (extrapGrid W₁ W₂) (extrapGrid V₁ V₂) =
      divAvgGrad L N (extrapGrid (w₁ - W₁) (w₂ - W₂)) (extrapGrid V₁ V₂) +
      divAvgGrad L N (extrapGrid w₁ w₂) (extrapGrid (v₁ - V₁) (v₂ - V₂)) by
    rw [← hsub, ← hsub, divAvgGrad_sub_left, divAvgGrad_sub_right]
    ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring, l2Inner_add_left]
  have h32 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have hl2_ext : l2Norm L N (extrapGrid (w₁ - W₁) (w₂ - W₂)) ≤
      2 * (l2Norm L N (w₂ - W₂) + l2Norm L N (w₁ - W₁)) := by
    rw [hext]; refine (l2Norm_sub_le L N _ _).trans ?_; rw [l2Norm_smul, l2Norm_smul, h32, h12]
    linarith [l2Norm_nonneg L N (w₂ - W₂), l2Norm_nonneg L N (w₁ - W₁)]
  have hgl2_ext : gradL2Norm L N (extrapGrid (v₁ - V₁) (v₂ - V₂)) ≤
      2 * (gradL2Norm L N (v₂ - V₂) + gradL2Norm L N (v₁ - V₁)) := by
    rw [hext]; refine (gradL2Norm_sub_le L N _ _).trans ?_
    rw [gradL2Norm_smul, gradL2Norm_smul, h32, h12]
    linarith [gradL2Norm_nonneg L N (v₂ - V₂), gradL2Norm_nonneg L N (v₁ - V₁)]
  have hV_inf : gradLInfNorm L N (extrapGrid V₁ V₂) ≤ 2 * (B + 1) := by
    rw [hext, sub_eq_add_neg]; refine (gradLInfNorm_add_le L N _ _).trans ?_
    rw [gradLInfNorm_neg, gradLInfNorm_smul, gradLInfNorm_smul, h32, h12]; linarith
  have hw_inf : lInfNorm N (extrapGrid w₁ w₂) ≤ 2 * B := by
    rw [hext]; refine (lInfNorm_sub_le N _ _).trans ?_; rw [lInfNorm_smul, lInfNorm_smul, h32, h12]
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    have : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h1a : Real.sqrt 2 * l2Norm L N (extrapGrid (w₁ - W₁) (w₂ - W₂)) ≤
      3 * (l2Norm L N (w₂ - W₂) + l2Norm L N (w₁ - W₁)) :=
    (mul_le_mul hsqrt2 hl2_ext (l2Norm_nonneg L N _) (by norm_num)).trans_eq (by ring)
  have h1 := (abs_l2Inner_divAvgGrad_le_gradLInf_right (L := L)
    (extrapGrid (w₁ - W₁) (w₂ - W₂)) (extrapGrid V₁ V₂) f).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul h1a hV_inf (gradLInfNorm_nonneg L N _)
        (by linarith [l2Norm_nonneg L N (w₂ - W₂), l2Norm_nonneg L N (w₁ - W₁)])).trans_eq
        (by ring : _ = 6 * (B + 1) * (l2Norm L N (w₂ - W₂) + l2Norm L N (w₁ - W₁))))
      (gradL2Norm_nonneg L N f))
  have h2 := (abs_l2Inner_divAvgGrad_le_lInf_left (L := L)
    (extrapGrid w₁ w₂) (extrapGrid (v₁ - V₁) (v₂ - V₂)) f).trans
    (mul_le_mul_of_nonneg_right (show lInfNorm N (extrapGrid w₁ w₂) *
        gradL2Norm L N (extrapGrid (v₁ - V₁) (v₂ - V₂)) ≤
        6 * (B + 1) * (gradL2Norm L N (v₂ - V₂) + gradL2Norm L N (v₁ - V₁)) by
      have := mul_le_mul hw_inf hgl2_ext (gradL2Norm_nonneg L N _) (by linarith)
      nlinarith [gradL2Norm_nonneg L N (v₂ - V₂), gradL2Norm_nonneg L N (v₁ - V₁)])
      (gradL2Norm_nonneg L N f))
  exact (abs_add_le _ _).trans (by linarith)

/-- **Lemma 3.4**: Under the $L^\infty$/$W^{1,\infty}$ bounds on the
reference and discrete solutions at time levels $m = k - 1, k$ ($k \ge 1$), the nonlinear error
terms `nonlinL2T1` and `nonlinL2T2` satisfy the $H^{-1}$ bilinear estimates with explicit constant
$C_B = 6(B + 1)$ depending only on $B$. -/
theorem lemma_nonlin_l2_bound {aₗ bₗ τ B : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ} (hB : 0 < B)
    {k : ℕ} (_hk : 1 ≤ k)
    (href : ∀ m, (m = k - 1 ∨ m = k) →
      lInfNorm N (refP aₗ bₗ L N p n ((m : ℝ) * τ)) +
        lInfNorm N (refN aₗ bₗ L N p n ((m : ℝ) * τ)) +
        gradLInfNorm L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)) ≤ B)
    (hnum : ∀ m, (m = k - 1 ∨ m = k) →
      let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
      lInfNorm N (seq m).p + lInfNorm N (seq m).n + gradLInfNorm L N (seq m).phi ≤ B + 1)
    (f : GridFun N) :
    (|l2Inner L N (nonlinL2T1 aₗ bₗ L N τ p n φ k) f| ≤
      6 * (B + 1) * (l2Norm L N (errL2P aₗ bₗ L N τ p n k) +
        l2Norm L N (errL2P aₗ bₗ L N τ p n (k - 1)) +
        gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) +
        gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ (k - 1))) * gradL2Norm L N f) ∧
    (|l2Inner L N (nonlinL2T2 aₗ bₗ L N τ p n φ k) f| ≤
      6 * (B + 1) * (l2Norm L N (errL2N aₗ bₗ L N τ p n k) +
        l2Norm L N (errL2N aₗ bₗ L N τ p n (k - 1)) +
        gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) +
        gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ (k - 1))) * gradL2Norm L N f) := by
  set seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  have hrP : ∀ m, (m = k - 1 ∨ m = k) → lInfNorm N (refP aₗ bₗ L N p n ((m : ℝ) * τ)) ≤ B :=
    fun m hm ↦ by linarith [href m hm, lInfNorm_nonneg N (refN aₗ bₗ L N p n ((m : ℝ) * τ)),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ))]
  have hrN : ∀ m, (m = k - 1 ∨ m = k) → lInfNorm N (refN aₗ bₗ L N p n ((m : ℝ) * τ)) ≤ B :=
    fun m hm ↦ by linarith [href m hm, lInfNorm_nonneg N (refP aₗ bₗ L N p n ((m : ℝ) * τ)),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ))]
  have hnPhi : ∀ m, (m = k - 1 ∨ m = k) → gradLInfNorm L N (seq m).phi ≤ B + 1 := fun m hm ↦ by
    have h := hnum m hm; dsimp only at h
    linarith [lInfNorm_nonneg N (seq m).p, lInfNorm_nonneg N (seq m).n]
  exact ⟨abs_l2Inner_divAvgGrad_diff_le hB _ _ _ _ _ _ _ _ f (hrP _ (Or.inl rfl))
      (hrP _ (Or.inr rfl)) (hnPhi _ (Or.inl rfl)) (hnPhi _ (Or.inr rfl)),
    by rw [nonlinL2T2, ← neg_sub, l2Inner_neg_left, abs_neg]
       exact abs_l2Inner_divAvgGrad_diff_le hB _ _ _ _ _ _ _ _ f (hrN _ (Or.inl rfl))
         (hrN _ (Or.inr rfl)) (hnPhi _ (Or.inl rfl)) (hnPhi _ (Or.inr rfl))⟩

end Lemma34

/-! ### 4. Theorem 3.1 and Remark 3.5 -/

section MainTheorem

/-- Combined squared ion-error functional
$S^k = \|\tilde{e}_p^k\|^2 + \|\tilde{e}_n^k\|^2 + \|e_p^k\|^2 + \|e_n^k\|^2$
used in the discrete Grönwall argument of Theorem 3.1. -/
noncomputable def errL2SumSq (aₗ bₗ L : ℝ) (N : ℕ) [NeZero N] (τ : ℝ)
    (p n : ℝ → ℝ × ℝ → ℝ) (k : ℕ) : ℝ :=
  l2Norm L N (errL2PTilde aₗ bₗ L N τ p n k) ^ 2 + l2Norm L N (errL2NTilde aₗ bₗ L N τ p n k) ^ 2 +
    l2Norm L N (errL2P aₗ bₗ L N τ p n k) ^ 2 + l2Norm L N (errL2N aₗ bₗ L N τ p n k) ^ 2

private lemma pow4_le_sq_add_sq (τ h : ℝ) : h ^ 4 ≤ (τ ^ 2 + h ^ 2) ^ 2 := by
  nlinarith [sq_nonneg τ, sq_nonneg h]

private lemma sq_add_sq_le_of_add_le {a b c τ h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbd : a + b ≤ c * (τ ^ 2 + h ^ 2)) : a ^ 2 + b ^ 2 ≤ c ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
  have := pow_le_pow_left₀ (add_nonneg ha hb) hbd 2
  nlinarith [mul_nonneg ha hb, show (c * (τ ^ 2 + h ^ 2)) ^ 2 = c ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 by ring]

private lemma h4_mul_sq_le {c τ h x : ℝ} (hx : 0 ≤ x) (hxh : x ≤ c * h ^ 2) :
    x ^ 2 ≤ c ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
  have := pow_le_pow_left₀ hx hxh 2
  have := mul_le_mul_of_nonneg_left (pow4_le_sq_add_sq τ h) (sq_nonneg c)
  linarith [show (c * h ^ 2) ^ 2 = c ^ 2 * h ^ 4 by ring]

private lemma telescope_gronwall_sum {S : ℕ → ℝ} {A β : ℝ} {r : ℕ}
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

section FixedGridHelpers

variable {aₗ bₗ L : ℝ} {N : ℕ} [NeZero N] {τ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}

private lemma errL2SumSq_nonneg (k : ℕ) : 0 ≤ errL2SumSq aₗ bₗ L N τ p n k := by
  unfold errL2SumSq; positivity

private lemma step1_species_bound {B : ℝ} (hτ : 0 < τ) {eTilde w ePhi R : GridFun N}
    (hw : lInfNorm N w ≤ B)
    (heq : τ⁻¹ • (eTilde - 0) = laplacianH L N eTilde + divAvgGrad L N w ePhi + R ∨
      τ⁻¹ • (eTilde - 0) = laplacianH L N eTilde - divAvgGrad L N w ePhi + R) :
    l2Norm L N eTilde ^ 2 ≤ 2 * τ ^ 2 * l2Norm L N R ^ 2 + τ * B ^ 2 * gradL2Norm L N ePhi ^ 2 := by
  have hsbp := summation_by_parts_laplacian L N eTilde eTilde; rw [← gradL2Norm_sq] at hsbp
  have hinner : τ⁻¹ * l2Norm L N eTilde ^ 2 + gradL2Norm L N eTilde ^ 2 ≤
      |l2Inner L N (divAvgGrad L N w ePhi) eTilde| + |l2Inner L N R eTilde| := by
    rcases heq with h | h <;> have ht := congrArg (fun z ↦ l2Inner L N z eTilde) h
    · simp only [sub_zero, l2Inner_smul_left, l2Inner_add_left, ← l2Norm_sq] at ht
      linarith [le_abs_self (l2Inner L N (divAvgGrad L N w ePhi) eTilde),
        le_abs_self (l2Inner L N R eTilde)]
    · simp only [sub_zero, l2Inner_smul_left, l2Inner_add_left, l2Inner_sub_left, ← l2Norm_sq] at ht
      linarith [neg_le_abs (l2Inner L N (divAvgGrad L N w ePhi) eTilde),
        le_abs_self (l2Inner L N R eTilde)]
  have hmul : l2Norm L N eTilde ^ 2 + τ * gradL2Norm L N eTilde ^ 2 ≤
      τ * |l2Inner L N (divAvgGrad L N w ePhi) eTilde| + τ * |l2Inner L N R eTilde| := by
    have hm := mul_le_mul_of_nonneg_left hinner hτ.le
    rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul, mul_add] at hm
  have hdiv := (abs_l2Inner_divAvgGrad_le_lInf_left w ePhi eTilde).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (gradL2Norm_nonneg L N ePhi)) (gradL2Norm_nonneg L N eTilde)
  have := mul_le_mul_of_nonneg_left hdiv hτ.le
  have := mul_le_mul_of_nonneg_left (abs_l2Inner_le L N R eTilde) hτ.le
  nlinarith [sq_nonneg (gradL2Norm L N eTilde - B * gradL2Norm L N ePhi),
    sq_nonneg (l2Norm L N eTilde - τ * l2Norm L N R), sq_nonneg (gradL2Norm L N eTilde)]

private lemma stepK_species_growth {B a b c d : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hB : 0 < B)
    {eNext eCurr Tnl R : GridFun N} (hmNext : IsMeanZero eNext) (hmCurr : IsMeanZero eCurr)
    (heq : τ⁻¹ • (eNext - eCurr) = (1 / 2 : ℝ) • laplacianH L N (eNext + eCurr) + Tnl + R)
    (hT : |l2Inner L N Tnl (eNext + eCurr)| ≤
      6 * (B + 1) * (a + b + c + d) * gradL2Norm L N (eNext + eCurr)) :
    l2Norm L N eNext ^ 2 - l2Norm L N eCurr ^ 2 ≤
      τ * (2 * L ^ 2 * l2Norm L N R ^ 2 + 288 * (B + 1) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) := by
  set v := eNext + eCurr
  have ht := congrArg (fun z ↦ l2Inner L N z v) heq
  rw [l2Inner_smul_left, l2Inner_sub_add_eq, l2Inner_add_left, l2Inner_add_left,
    l2Inner_smul_left] at ht
  have hsbp := summation_by_parts_laplacian L N v v; rw [← gradL2Norm_sq] at hsbp
  have hR : |l2Inner L N R v| ≤
      (1 / 8 : ℝ) * gradL2Norm L N v ^ 2 + 2 * L ^ 2 * l2Norm L N R ^ 2 := by
    have := (abs_l2Inner_le L N R v).trans (mul_le_mul_of_nonneg_left
      (l2Norm_le_mul_gradL2Norm hL (isMeanZero_add hmNext hmCurr)) (l2Norm_nonneg L N R))
    nlinarith [sq_nonneg (gradL2Norm L N v / 2 - 2 * L * l2Norm L N R)]
  have hT2 : |l2Inner L N Tnl v| ≤
      (1 / 8 : ℝ) * gradL2Norm L N v ^ 2 + 288 * (B + 1) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    have hsq4 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have hy : 6 * (B + 1) * (a + b + c + d) * gradL2Norm L N v ≤
        (1 / 8 : ℝ) * gradL2Norm L N v ^ 2 + 72 * (B + 1) ^ 2 * (a + b + c + d) ^ 2 := by
      nlinarith [sq_nonneg (gradL2Norm L N v / 2 - 12 * (B + 1) * (a + b + c + d))]
    linarith [mul_le_mul_of_nonneg_left hsq4 (show (0 : ℝ) ≤ 72 * (B + 1) ^ 2 by positivity)]
  have hm := mul_le_mul_of_nonneg_left (by
    nlinarith [le_abs_self (l2Inner L N Tnl v), le_abs_self (l2Inner L N R v),
      sq_nonneg (gradL2Norm L N v), hB] : τ⁻¹ * (l2Norm L N eNext ^ 2 - l2Norm L N eCurr ^ 2) ≤
      2 * L ^ 2 * l2Norm L N R ^ 2 + 288 * (B + 1) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) hτ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul] at hm

private lemma errL2_phi_grad_sq_le (hL : 0 < L)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) (m : ℕ) :
    gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ m) ^ 2 ≤
      3 * L ^ 2 * (l2Norm L N (errL2P aₗ bₗ L N τ p n m) ^ 2 +
        l2Norm L N (errL2N aₗ bₗ L N τ p n m) ^ 2 +
        l2Norm L N (truncPhi aₗ bₗ L N p n φ ((m : ℝ) * τ)) ^ 2) := by
  set a := l2Norm L N (errL2P aₗ bₗ L N τ p n m); set b := l2Norm L N (errL2N aₗ bₗ L N τ p n m)
  set c := l2Norm L N (truncPhi aₗ bₗ L N p n φ ((m : ℝ) * τ))
  have h2 := pow_le_pow_left₀ (gradL2Norm_nonneg L N _)
    (errL2_phi_grad_bound (aₗ := aₗ) (bₗ := bₗ) (τ := τ) (p := p) (n := n) (φ := φ)
      hL hp0 hn0 m) 2
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c), sq_nonneg L]

private lemma errL2SumSq_step_growth {B Ctr h : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hB : 0 < B)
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
    (href : ∀ m, (m = k - 1 ∨ m = k) → lInfNorm N (refP aₗ bₗ L N p n ((m : ℝ) * τ)) +
      lInfNorm N (refN aₗ bₗ L N p n ((m : ℝ) * τ)) +
      gradLInfNorm L N (refPhi aₗ bₗ L N φ ((m : ℝ) * τ)) ≤ B)
    (hnum : ∀ m, (m = k - 1 ∨ m = k) →
      let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
      lInfNorm N (seq m).p + lInfNorm N (seq m).n + gradLInfNorm L N (seq m).phi ≤ B + 1)
    (htr_pn : l2Norm L N (truncP aₗ bₗ L N τ p n φ k) +
      l2Norm L N (truncN aₗ bₗ L N τ p n φ k) ≤ Ctr * (τ ^ 2 + h ^ 2))
    (htr_phik : l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) ≤ Ctr * h ^ 2)
    (htr_phip : l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ)) ≤ Ctr * h ^ 2) :
    let K := max (4 * L ^ 2) (1152 * (B + 1) ^ 2 * (6 * L ^ 2 + 1))
    errL2SumSq aₗ bₗ L N τ p n (k + 1) - errL2SumSq aₗ bₗ L N τ p n k ≤
      3 * K * τ * Ctr ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 +
        K * τ * (errL2SumSq aₗ bₗ L N τ p n k + errL2SumSq aₗ bₗ L N τ p n (k - 1)) := by
  dsimp only; set K := max (4 * L ^ 2) (1152 * (B + 1) ^ 2 * (6 * L ^ 2 + 1))
  set eP := errL2P aₗ bₗ L N τ p n; set eN := errL2N aₗ bₗ L N τ p n
  set ePT := errL2PTilde aₗ bₗ L N τ p n; set eNT := errL2NTilde aₗ bₗ L N τ p n
  set ePhi := errL2Phi aₗ bₗ L N τ p n φ; set S := errL2SumSq aₗ bₗ L N τ p n
  set rp2 := l2Norm L N (truncP aₗ bₗ L N τ p n φ k) ^ 2
  set rn2 := l2Norm L N (truncN aₗ bₗ L N τ p n φ k) ^ 2
  set rf_k := l2Norm L N (truncPhi aₗ bₗ L N p n φ ((k : ℝ) * τ)) ^ 2
  set rf_p := l2Norm L N (truncPhi aₗ bₗ L N p n φ (((k - 1 : ℕ) : ℝ) * τ)) ^ 2
  have hgP := stepK_species_growth hL hτ hB (errL2PTilde_isMeanZero hL hτ hp0 (k + 1) hpk1)
    (errL2P_isMeanZero hL hp0 k hpk) (errL2_step_p_eq (φ := φ) hτ hk)
    (lemma_nonlin_l2_bound hB hk href hnum _).1
  have hgN := stepK_species_growth hL hτ hB (errL2NTilde_isMeanZero hL hτ hn0 (k + 1) hnk1)
    (errL2N_isMeanZero hL hn0 k hnk) (errL2_step_n_eq (φ := φ) hτ hk)
    (lemma_nonlin_l2_bound hB hk href hnum _).2
  have hck := lemma_l2_projection_error_contraction (τ := τ) hL hp0 hn0 k hpref_k hnref_k
  have hck1 := lemma_l2_projection_error_contraction (τ := τ) hL hp0 hn0 (k + 1) hpref hnref
  have hSdiff : S (k + 1) - S k ≤ 2 * ((l2Norm L N (ePT (k + 1)) ^ 2 - l2Norm L N (eP k) ^ 2) +
      (l2Norm L N (eNT (k + 1)) ^ 2 - l2Norm L N (eN k) ^ 2)) := by
    dsimp only [S, eP, eN, ePT, eNT]; unfold errL2SumSq
    linarith [hck.1, hck.2, hck1.1, hck1.2, sq_nonneg (l2Norm L N (eP k - ePT k)),
      sq_nonneg (l2Norm L N (eN k - eNT k)), sq_nonneg (l2Norm L N (eP (k + 1) - ePT (k + 1))),
      sq_nonneg (l2Norm L N (eN (k + 1) - eNT (k + 1)))]
  have hphk := errL2_phi_grad_sq_le (τ := τ) (φ := φ) hL hp0 hn0 k
  have hphk1 := errL2_phi_grad_sq_le (τ := τ) (φ := φ) hL hp0 hn0 (k - 1)
  have hpn_le : ∀ m, l2Norm L N (eP m) ^ 2 + l2Norm L N (eN m) ^ 2 ≤ S m := fun m ↦ by
    dsimp only [S, eP, eN]; unfold errL2SumSq
    linarith [sq_nonneg (l2Norm L N (ePT m)), sq_nonneg (l2Norm L N (eNT m))]
  have hinner_le : l2Norm L N (eP k) ^ 2 + l2Norm L N (eP (k - 1)) ^ 2 + l2Norm L N (eN k) ^ 2 +
        l2Norm L N (eN (k - 1)) ^ 2 + 2 * gradL2Norm L N (ePhi k) ^ 2 +
        2 * gradL2Norm L N (ePhi (k - 1)) ^ 2 ≤
      (6 * L ^ 2 + 1) * (rf_k + rf_p + S k + S (k - 1)) := by
    have hL2 : 0 ≤ 6 * L ^ 2 := by positivity
    have hrf : 0 ≤ rf_k + rf_p := by dsimp only [rf_k, rf_p]; positivity
    nlinarith [hphk, hphk1, hpn_le k, hpn_le (k - 1)]
  have hSnn : ∀ m, 0 ≤ S m := fun m ↦ by dsimp only [S]; unfold errL2SumSq; positivity
  have hBmul := mul_le_mul_of_nonneg_left hinner_le (show 0 ≤ 576 * (B + 1) ^ 2 by positivity)
  have hK1 : 4 * L ^ 2 * (rp2 + rn2) ≤ K * (rp2 + rn2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp only [rp2, rn2]; positivity)
  have hK2 : 576 * (B + 1) ^ 2 * (6 * L ^ 2 + 1) * (rf_k + rf_p + S k + S (k - 1)) ≤
      K * (rf_k + rf_p + S k + S (k - 1)) := mul_le_mul_of_nonneg_right
    ((by linarith [show 0 ≤ 576 * (B + 1) ^ 2 * (6 * L ^ 2 + 1) by positivity] :
      576 * (B + 1) ^ 2 * (6 * L ^ 2 + 1) ≤ 1152 * (B + 1) ^ 2 * (6 * L ^ 2 + 1)).trans
      (le_max_right _ _))
    (add_nonneg (add_nonneg (by dsimp only [rf_k, rf_p]; positivity) (hSnn k)) (hSnn (k - 1)))
  have hpn_sq := sq_add_sq_le_of_add_le (l2Norm_nonneg L N _) (l2Norm_nonneg L N _) htr_pn
  have hrf_k_sq := h4_mul_sq_le (τ := τ) (l2Norm_nonneg L N _) htr_phik
  have hrf_p_sq := h4_mul_sq_le (τ := τ) (l2Norm_nonneg L N _) htr_phip
  have hKnn : 0 ≤ K * τ := mul_nonneg (lt_of_lt_of_le (by positivity : 0 < 4 * L ^ 2)
    (le_max_left _ _)).le hτ.le
  have := mul_le_mul_of_nonneg_left (show rp2 + rn2 + rf_k + rf_p ≤
    3 * Ctr ^ 2 * (τ ^ 2 + h ^ 2) ^ 2 by linarith) hKnn
  have := mul_le_mul_of_nonneg_left (by linarith :
    4 * L ^ 2 * (rp2 + rn2) + 576 * (B + 1) ^ 2 * (l2Norm L N (eP k) ^ 2 +
      l2Norm L N (eP (k - 1)) ^ 2 + l2Norm L N (eN k) ^ 2 + l2Norm L N (eN (k - 1)) ^ 2 +
      2 * gradL2Norm L N (ePhi k) ^ 2 + 2 * gradL2Norm L N (ePhi (k - 1)) ^ 2) ≤
    K * (rp2 + rn2 + rf_k + rf_p + S k + S (k - 1))) hτ.le
  linarith

private lemma errL2_components_le_of_sumSq {M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (h : errL2SumSq aₗ bₗ L N τ p n k + gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) ^ 2 ≤ M ^ 2) :
    l2Norm L N (errL2P aₗ bₗ L N τ p n k) ≤ M ∧ l2Norm L N (errL2N aₗ bₗ L N τ p n k) ≤ M ∧
    l2Norm L N (errL2PTilde aₗ bₗ L N τ p n k) ≤ M ∧
    l2Norm L N (errL2NTilde aₗ bₗ L N τ p n k) ≤ M ∧
    gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) ≤ M := by
  have hle : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ M ^ 2 → x ≤ M := fun x hx hq ↦ by nlinarith
  unfold errL2SumSq at h
  refine ⟨hle _ (l2Norm_nonneg L N _) ?_, hle _ (l2Norm_nonneg L N _) ?_,
    hle _ (l2Norm_nonneg L N _) ?_, hle _ (l2Norm_nonneg L N _) ?_,
    hle _ (gradL2Norm_nonneg L N _) ?_⟩ <;>
    linarith [sq_nonneg (l2Norm L N (errL2PTilde aₗ bₗ L N τ p n k)),
      sq_nonneg (l2Norm L N (errL2NTilde aₗ bₗ L N τ p n k)),
      sq_nonneg (l2Norm L N (errL2P aₗ bₗ L N τ p n k)),
      sq_nonneg (l2Norm L N (errL2N aₗ bₗ L N τ p n k)),
      sq_nonneg (gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k))]

private lemma step1_sumSq_bound {B Ctr : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N))
    (hr0 : lInfNorm N (refP aₗ bₗ L N p n 0) + lInfNorm N (refN aₗ bₗ L N p n 0) +
      gradLInfNorm L N (refPhi aₗ bₗ L N φ 0) ≤ B)
    (hadm1 : refP aₗ bₗ L N p n ((1 : ℕ) * τ) ∈
        AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)) ∧
      refN aₗ bₗ L N p n ((1 : ℕ) * τ) ∈ AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)))
    (hphi0_sq : gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ 0) ^ 2 ≤
      L ^ 2 * Ctr ^ 2 * (meshSize L N) ^ 4)
    (htr0 : l2Norm L N (truncP0 aₗ bₗ L N τ p n φ) + l2Norm L N (truncN0 aₗ bₗ L N τ p n φ) ≤
      Ctr * (τ + (meshSize L N) ^ 2)) :
    errL2SumSq aₗ bₗ L N τ p n 1 ≤
      (8 * Ctr ^ 2 + 4 * B ^ 2 * L ^ 2 * Ctr ^ 2) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2 := by
  set h := meshSize L N
  have hrP0 : lInfNorm N (refP aₗ bₗ L N p n 0) ≤ B := by
    linarith [lInfNorm_nonneg N (refN aₗ bₗ L N p n 0),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ 0)]
  have hrN0 : lInfNorm N (refN aₗ bₗ L N p n 0) ≤ B := by
    linarith [lInfNorm_nonneg N (refP aₗ bₗ L N p n 0),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ 0)]
  have heqP1 := errL2_step0_p_eq (n := n) (φ := φ) hτ hp0.ne'; rw [errL2P_zero hp0.ne'] at heqP1
  have heqN1 := errL2_step0_n_eq (p := p) (φ := φ) hτ hn0.ne'; rw [errL2N_zero hn0.ne'] at heqN1
  have hbP1 := step1_species_bound hτ hrP0 (Or.inl heqP1)
  have hbN1 := step1_species_bound hτ hrN0 (Or.inr heqN1)
  have hcon1 := lemma_l2_projection_error_contraction (τ := τ) hL hp0 hn0 1 hadm1.1 hadm1.2
  have hR0_sq : l2Norm L N (truncP0 aₗ bₗ L N τ p n φ) ^ 2 +
      l2Norm L N (truncN0 aₗ bₗ L N τ p n φ) ^ 2 ≤ Ctr ^ 2 * (τ + h ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (add_nonneg (l2Norm_nonneg L N _) (l2Norm_nonneg L N _)) htr0 2
    nlinarith [mul_nonneg (l2Norm_nonneg L N (truncP0 aₗ bₗ L N τ p n φ))
      (l2Norm_nonneg L N (truncN0 aₗ bₗ L N τ p n φ))]
  have hS1_tilde : errL2SumSq aₗ bₗ L N τ p n 1 ≤
      2 * (l2Norm L N (errL2PTilde aₗ bₗ L N τ p n 1) ^ 2 +
        l2Norm L N (errL2NTilde aₗ bₗ L N τ p n 1) ^ 2) := by
    unfold errL2SumSq; linarith [hcon1.1, hcon1.2,
      sq_nonneg (l2Norm L N (errL2P aₗ bₗ L N τ p n 1 - errL2PTilde aₗ bₗ L N τ p n 1)),
      sq_nonneg (l2Norm L N (errL2N aₗ bₗ L N τ p n 1 - errL2NTilde aₗ bₗ L N τ p n 1))]
  have hsqτ : τ ^ 2 * (τ + h ^ 2) ^ 2 ≤ 2 * (τ ^ 2 + h ^ 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (τ - h ^ 2)] :
      (τ + h ^ 2) ^ 2 ≤ 2 * (τ ^ 2 + h ^ 4)) (sq_nonneg τ)
    have h3 : τ ^ 2 * h ^ 4 ≤ h ^ 4 := mul_le_of_le_one_left (by positivity) (by nlinarith)
    nlinarith [sq_nonneg (τ * h)]
  have hτh4 : τ * h ^ 4 ≤ (τ ^ 2 + h ^ 2) ^ 2 :=
    (mul_le_of_le_one_left (by positivity) hτ1.le).trans (pow4_le_sq_add_sq τ h)
  linarith [mul_le_mul_of_nonneg_left hR0_sq (show 0 ≤ 4 * τ ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hsqτ (show 0 ≤ 4 * Ctr ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hphi0_sq (show 0 ≤ 4 * τ * B ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hτh4 (show 0 ≤ 4 * B ^ 2 * L ^ 2 * Ctr ^ 2 by positivity)]

private lemma lInf_bound_from_l2_err {T C₀ B C : ℝ} (hL : 0 < L) (hC : 0 < C) (hτ : 0 < τ)
    (hcfl : τ ≤ C₀ * meshSize L N)
    (hhM : meshSize L N < 1 / (3 * Real.sqrt (C * Real.exp (C * T)) * (C₀ ^ 2 + 1))) {j : ℕ}
    (hj : (j : ℝ) * τ ≤ T)
    (href : lInfNorm N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) +
      lInfNorm N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) +
      gradLInfNorm L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)) ≤ B)
    (herr : errL2SumSq aₗ bₗ L N τ p n j + gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ j) ^ 2 ≤
      C * Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2) :
    let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
    lInfNorm N (seq j).p + lInfNorm N (seq j).n + gradLInfNorm L N (seq j).phi ≤ B + 1 := by
  set h := meshSize L N; have hh : 0 < h := meshSize_pos hL
  set M_ind := 3 * Real.sqrt (C * Real.exp (C * T)) * (C₀ ^ 2 + 1)
  have hM_ind : 0 < M_ind := by positivity
  set seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  set ePj := errL2P aₗ bₗ L N τ p n j; set eNj := errL2N aₗ bₗ L N τ p n j
  set ePhij := errL2Phi aₗ bₗ L N τ p n φ j
  have herrT : errL2SumSq aₗ bₗ L N τ p n j + gradL2Norm L N ePhij ^ 2 ≤
      (Real.sqrt (C * Real.exp (C * T)) * (τ ^ 2 + h ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hj hC.le])) hC.le) (sq_nonneg _))
  rcases errL2_components_le_of_sumSq (by positivity) herrT with ⟨hep, hen, _, _, hephi⟩
  have hinv : lInfNorm N ePj + lInfNorm N eNj + gradLInfNorm L N ePhij ≤ 1 := by
    have h1 := lInfNorm_le_inv_mul_l2Norm hL ePj; have h2 := lInfNorm_le_inv_mul_l2Norm hL eNj
    have h3 := gradLInfNorm_le_inv_mul_gradL2Norm hL ePhij
    have hτh : τ ^ 2 + h ^ 2 ≤ (C₀ ^ 2 + 1) * h ^ 2 := by nlinarith [pow_le_pow_left₀ hτ.le hcfl 2]
    have hstep := mul_le_mul_of_nonneg_left hτh
      (show 0 ≤ 3 * Real.sqrt (C * Real.exp (C * T)) by positivity)
    have := mul_le_mul_of_nonneg_left (by dsimp only [M_ind]; linarith :
      l2Norm L N ePj + l2Norm L N eNj + gradL2Norm L N ePhij ≤ M_ind * h ^ 2) (inv_nonneg.mpr hh.le)
    have hsimp : h⁻¹ * (M_ind * h ^ 2) = M_ind * h := by field_simp [hh.ne']
    linarith [(lt_div_iff₀ hM_ind).mp hhM]
  have htri_p : lInfNorm N (seq j).p ≤ lInfNorm N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) +
      lInfNorm N ePj := by
    rw [show (seq j).p = refP aₗ bₗ L N p n ((j : ℝ) * τ) - ePj by
      dsimp only [ePj]; rw [errL2P_def]; ext q; simp only [Pi.sub_apply]; ring]
    exact lInfNorm_sub_le N _ _
  have htri_n : lInfNorm N (seq j).n ≤ lInfNorm N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) +
      lInfNorm N eNj := by
    rw [show (seq j).n = refN aₗ bₗ L N p n ((j : ℝ) * τ) - eNj by
      dsimp only [eNj]; rw [errL2N_def]; ext q; simp only [Pi.sub_apply]; ring]
    exact lInfNorm_sub_le N _ _
  have htri_phi : gradLInfNorm L N (seq j).phi ≤
      gradLInfNorm L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)) + gradLInfNorm L N ePhij := by
    rw [show (seq j).phi = refPhi aₗ bₗ L N φ ((j : ℝ) * τ) + (-ePhij) by
      dsimp only [ePhij]; rw [errL2Phi_def]; ext q
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring, ← gradLInfNorm_neg L N ePhij]
    exact gradLInfNorm_add_le L N _ _
  linarith

private lemma combine_phi_err_sq {Ctr C₄ C : ℝ} (hL : 0 < L) (hτ : 0 ≤ τ) (hC : 0 < C)
    (hCcomb : (3 * L ^ 2 + 1) * C₄ + 3 * L ^ 2 * Ctr ^ 2 ≤ C)
    (hp0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (p 0)) (constOne N))
    (hn0 : 0 < l2Inner L N (interpGrid aₗ bₗ L N (n 0)) (constOne N)) {j : ℕ}
    (htrj : l2Norm L N (truncPhi aₗ bₗ L N p n φ ((j : ℝ) * τ)) ≤ Ctr * (meshSize L N) ^ 2)
    (hSj : errL2SumSq aₗ bₗ L N τ p n j ≤
      C₄ * Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2) :
    errL2SumSq aₗ bₗ L N τ p n j + gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ j) ^ 2 ≤
      C * Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2 := by
  set h := meshSize L N
  have hphij := errL2_phi_grad_sq_le (τ := τ) (φ := φ) hL hp0 hn0 j
  have htr_sq := h4_mul_sq_le (τ := τ) (l2Norm_nonneg L N _) htrj
  have hpnj : l2Norm L N (errL2P aₗ bₗ L N τ p n j) ^ 2 +
      l2Norm L N (errL2N aₗ bₗ L N τ p n j) ^ 2 ≤ errL2SumSq aₗ bₗ L N τ p n j := by
    unfold errL2SumSq; linarith [sq_nonneg (l2Norm L N (errL2PTilde aₗ bₗ L N τ p n j)),
      sq_nonneg (l2Norm L N (errL2NTilde aₗ bₗ L N τ p n j))]
  linarith [mul_le_mul_of_nonneg_left (add_le_add hpnj htr_sq) (show 0 ≤ 3 * L ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hSj (show 0 ≤ 3 * L ^ 2 + 1 by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity : 0 ≤ C * (j : ℝ) * τ))
      (show 0 ≤ 3 * L ^ 2 * Ctr ^ 2 by positivity)) (sq_nonneg (τ ^ 2 + h ^ 2)),
    mul_le_mul_of_nonneg_right hCcomb
      (show 0 ≤ Real.exp (C * (j : ℝ) * τ) * (τ ^ 2 + h ^ 2) ^ 2 by positivity)]

private lemma unbias_l2_interp_sub_le {Cfac B : ℝ} (u : ℝ → ℝ × ℝ → ℝ) (t ε : ℝ) (v : GridFun N)
    (hL : 0 < L) (hCfac : 0 < Cfac) (hB : 0 < B) (he : |ε| ≤ Cfac * (meshSize L N) ^ 2)
    (he2 : |ε| ≤ 1 / 2) (hinf : lInfNorm N ((1 + ε) • interpGrid aₗ bₗ L N (u t)) ≤ B) :
    l2Norm L N (interpGrid aₗ bₗ L N (u t) - v) ≤
      l2Norm L N ((1 + ε) • interpGrid aₗ bₗ L N (u t) - v) +
        2 * Cfac * L * B * (τ ^ 2 + (meshSize L N) ^ 2) := by
  have h1e_pos : 0 < 1 + ε := by linarith [(abs_le.mp he2).1]
  rw [show interpGrid aₗ bₗ L N (u t) - v = ((1 + ε) • interpGrid aₗ bₗ L N (u t) - v) -
      (ε / (1 + ε)) • ((1 + ε) • interpGrid aₗ bₗ L N (u t)) by
    ext q; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h1e_pos.ne']; ring]
  refine (l2Norm_sub_le L N _ _).trans ?_; rw [l2Norm_smul, abs_div, abs_of_pos h1e_pos]
  have hdiv : |ε| / (1 + ε) ≤ 2 * |ε| := by
    rw [div_le_iff₀ h1e_pos]; nlinarith [abs_nonneg ε, (abs_le.mp he2).1]
  linarith [mul_le_mul hdiv (l2Norm_le_mul_lInfNorm hL.le ((1 + ε) • interpGrid aₗ bₗ L N (u t)))
      (l2Norm_nonneg L N _) (by positivity),
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he zero_le_two) hL.le)
      hinf (lInfNorm_nonneg N _) (by positivity),
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg τ) :
      (meshSize L N) ^ 2 ≤ τ ^ 2 + (meshSize L N) ^ 2) (show 0 ≤ 2 * Cfac * L * B by positivity)]

end FixedGridHelpers

/-- Core induction of Theorem 3.1 (`\label{thm:main}`, `\eqref{eq:ind:1}`–`\eqref{eq:ind:2}`):
under Assumption (A) and the CFL condition $\tau \le C_0 h$, for sufficiently small $\tau < \tau_0$
and $h < h_0$, every time level $0 \le k \le T / \tau$ satisfies both the uniform $W^{1,\infty}$
bound `\eqref{eq:ind:1}` and the exponential discrete $L^2$/$H^1$ error estimate `\eqref{eq:ind:2}`
with constants $B, C > 0$ independent of $h$, $\tau$, and $k$. -/
theorem theorem_l2_induction {aₗ bₗ L T C₀ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hC₀ : 0 < C₀) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 4 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 4 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ) :
    ∃ B > 0, ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize L N < h₀ → τ ≤ C₀ * meshSize L N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ T →
        let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
        (lInfNorm N (refP aₗ bₗ L N p n ((k : ℝ) * τ)) +
            lInfNorm N (refN aₗ bₗ L N p n ((k : ℝ) * τ)) +
            gradLInfNorm L N (refPhi aₗ bₗ L N φ ((k : ℝ) * τ)) ≤ B) ∧
        (lInfNorm N (seq k).p + lInfNorm N (seq k).n + gradLInfNorm L N (seq k).phi ≤ B + 1) ∧
        (errL2SumSq aₗ bₗ L N τ p n k + gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) ^ 2 ≤
          C * Real.exp (C * (k : ℝ) * τ) * (τ ^ 2 + (meshSize L N) ^ 2) ^ 2) := by
  have hp12 := hp.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 4)
  have hn12 := hn.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 4)
  have hφ12 := hφ.mono (by omega : 1 ≤ 3) (by omega : 2 ≤ 4)
  obtain ⟨hf_h, hfh_pos, _, _, hfac⟩ := exists_factor_bounds hL hT hsol hp12 hn12 hφ12
  obtain ⟨hb_h, hbh_pos, B, hB, href_bd⟩ := exists_ref_inf_bounds hL hT hsol hp12 hn12 hφ12
  obtain ⟨ht_h, hth_pos, Ctr, hCtr, htrunc⟩ := lemma_local_truncation hL hT hsol hp hn hφ
  set K : ℝ := max (4 * L ^ 2) (1152 * (B + 1) ^ 2 * (6 * L ^ 2 + 1))
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C₁ : ℝ := 3 * L ^ 2 * Ctr ^ 2; set C₂ : ℝ := 8 * Ctr ^ 2 + 4 * B ^ 2 * L ^ 2 * Ctr ^ 2
  set C₄ : ℝ := C₂ + 3 * K * T * Ctr ^ 2
  set C : ℝ := max (2 * K) (max (C₁ + 1) ((3 * L ^ 2 + 1) * C₄ + 3 * L ^ 2 * Ctr ^ 2))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * K) (le_max_left _ _)
  have hC_ge_comb : (3 * L ^ 2 + 1) * C₄ + 3 * L ^ 2 * Ctr ^ 2 ≤ C :=
    (le_max_right (C₁ + 1) _).trans (le_max_right (2 * K) _)
  set M_ind : ℝ := 3 * Real.sqrt (C * Real.exp (C * T)) * (C₀ ^ 2 + 1)
  refine ⟨B, hB, 1, zero_lt_one, min (min hf_h hb_h) (min ht_h (1 / M_ind)),
    lt_min (lt_min hfh_pos hbh_pos) (lt_min hth_pos (by positivity)), C, hC,
    fun N _ τ hτ hτ1 hhlt hcfl ↦ ?_⟩
  set h := meshSize L N; set S := errL2SumSq aₗ bₗ L N τ p n
  set ePhi := errL2Phi aₗ bₗ L N τ p n φ
  have hhf : h < hf_h := (hhlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hhb : h < hb_h := (hhlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hht : h < ht_h := (hhlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hhM : h < 1 / M_ind := (hhlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hfacN := hfac N hhf; have htrN := htrunc N hht τ hτ
  have h0I : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hp0 := (hfacN.2.1 0 h0I).1; have hn0 := (hfacN.2.1 0 h0I).2.1
  have href_k : ∀ j : ℕ, (j : ℝ) * τ ≤ T → lInfNorm N (refP aₗ bₗ L N p n ((j : ℝ) * τ)) +
      lInfNorm N (refN aₗ bₗ L N p n ((j : ℝ) * τ)) +
      gradLInfNorm L N (refPhi aₗ bₗ L N φ ((j : ℝ) * τ)) ≤ B :=
    fun j hj ↦ href_bd N hhb ((j : ℝ) * τ) ⟨by positivity, hj⟩
  have hadm_k : ∀ j : ℕ, (j : ℝ) * τ ≤ T →
      refP aₗ bₗ L N p n ((j : ℝ) * τ) ∈ AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)) ∧
      refN aₗ bₗ L N p n ((j : ℝ) * τ) ∈ AdmissibleMass L N (initMass aₗ bₗ L N (p 0) (n 0)) :=
    fun j hj ↦ by
      have ht : (j : ℝ) * τ ∈ Set.Icc 0 T := ⟨by positivity, hj⟩; have hft := hfacN.2.1 _ ht
      exact ⟨⟨refP_nonneg hft.2.2.1 (fun q ↦ (hsol.1 _ ht q).1), refP_mass hft.1.ne'⟩,
        ⟨refN_nonneg hft.2.2.2.1 (fun q ↦ (hsol.1 _ ht q).2), refN_mass hft.2.1.ne'⟩⟩
  have hSnn : ∀ i, 0 ≤ S i := fun i ↦ by dsimp only [S]; unfold errL2SumSq; positivity
  have hS0 : S 0 = 0 := by
    dsimp only [S]; unfold errL2SumSq; rw [errL2P_zero hp0.ne', errL2PTilde_zero hp0.ne',
      errL2N_zero hn0.ne', errL2NTilde_zero hn0.ne']; simp
  have hphi0_sq : gradL2Norm L N (ePhi 0) ^ 2 ≤ L ^ 2 * Ctr ^ 2 * h ^ 4 := by
    have h1 := errL2_phi_grad_bound (τ := τ) (φ := φ) hL hp0 hn0 0
    rw [errL2P_zero hp0.ne', errL2N_zero hn0.ne', l2Norm_zero, zero_add, zero_add] at h1
    have hsq := pow_le_pow_left₀ (gradL2Norm_nonneg L N _)
      (h1.trans (mul_le_mul_of_nonneg_left (htrN.1 0 (by simp [hT.le])) hL.le)) 2
    linarith [show (L * (Ctr * h ^ 2)) ^ 2 = L ^ 2 * Ctr ^ 2 * h ^ 4 by ring]
  have hS1_le : ((1 : ℕ) : ℝ) * τ ≤ T → S 1 ≤ C₂ * (τ ^ 2 + h ^ 2) ^ 2 :=
    fun h1T ↦ step1_sumSq_bound hL hτ hτ1 hp0 hn0 (href_bd N hhb 0 h0I) (hadm_k 1 h1T)
      hphi0_sq (htrN.2.1 (by simpa using h1T))
  have hC24 : C₂ ≤ C₄ := by dsimp only [C₄]; linarith [show 0 ≤ 3 * K * T * Ctr ^ 2 by positivity]
  have hind : ∀ m : ℕ, (m : ℝ) * τ ≤ T →
      (let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
       lInfNorm N (seq m).p + lInfNorm N (seq m).n + gradLInfNorm L N (seq m).phi ≤ B + 1) ∧
      (S m + gradL2Norm L N (ePhi m) ^ 2 ≤
        C * Real.exp (C * (m : ℝ) * τ) * (τ ^ 2 + h ^ 2) ^ 2) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmT; rcases m with _ | _ | r
      · have herr0 : S 0 + gradL2Norm L N (ePhi 0) ^ 2 ≤
            C * Real.exp (C * (0 : ℕ) * τ) * (τ ^ 2 + h ^ 2) ^ 2 := by
          rw [hS0, zero_add, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
          have hC1_le : L ^ 2 * Ctr ^ 2 ≤ C := by
            have := (le_max_left (C₁ + 1) ((3 * L ^ 2 + 1) * C₄ + 3 * L ^ 2 * Ctr ^ 2)).trans
              (le_max_right (2 * K) _)
            dsimp only [C₁] at this; linarith [show 0 ≤ L ^ 2 * Ctr ^ 2 by positivity]
          exact hphi0_sq.trans (mul_le_mul hC1_le (pow4_le_sq_add_sq τ h) (by positivity) hC.le)
        exact ⟨lInf_bound_from_l2_err hL hC hτ hcfl hhM hmT (href_k 0 hmT) herr0, herr0⟩
      · have hS1_exp : S 1 ≤ C₄ * Real.exp (C * ((1 : ℕ) : ℝ) * τ) * (τ ^ 2 + h ^ 2) ^ 2 := by
          linarith [hS1_le hmT, mul_le_mul_of_nonneg_right hC24 (sq_nonneg (τ ^ 2 + h ^ 2)),
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.one_le_exp (by positivity : 0 ≤ C * ((1 : ℕ) : ℝ) * τ))
              (show 0 ≤ C₄ by positivity)) (sq_nonneg (τ ^ 2 + h ^ 2))]
        have herr1 := combine_phi_err_sq hL hτ.le hC hC_ge_comb hp0 hn0 (htrN.1 1 hmT) hS1_exp
        exact ⟨lInf_bound_from_l2_err hL hC hτ hcfl hhM hmT (href_k 1 hmT) herr1, herr1⟩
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
          exact errL2SumSq_step_growth hL hτ hB hp0 hn0 hl1 hft_l.1.ne' hft_l1.1.ne'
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
          · have htel := telescope_gronwall_sum (S := S)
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
        have herr_r2 := combine_phi_err_sq hL hτ.le hC hC_ge_comb hp0 hn0
          (htrN.1 (r + 2) hmT) hS_exp
        exact ⟨lInf_bound_from_l2_err hL hC hτ hcfl hhM hmT (href_k (r + 2) hmT) herr_r2, herr_r2⟩
  exact fun k hkT ↦ ⟨href_k k hkT, (hind k hkT).1, (hind k hkT).2⟩

private lemma errL2_all_estimates {aₗ bₗ L T C₀ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hC₀ : 0 < C₀) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 4 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 4 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize L N < h₀ → τ ≤ C₀ * meshSize L N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ T →
        let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
        (l2Norm L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ)) - (seq k).p) +
            l2Norm L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ)) - (seq k).n) +
            gradL2Norm L N (interpGrid aₗ bₗ L N (φ ((k : ℝ) * τ)) - (seq k).phi) ≤
          C * (τ ^ 2 + (meshSize L N) ^ 2)) ∧
        (l2Norm L N (laplacianH L N (interpGrid aₗ bₗ L N (φ ((k : ℝ) * τ)) - (seq k).phi)) ≤
          C * (τ ^ 2 + (meshSize L N) ^ 2)) ∧
        (lInfNorm N (interpGrid aₗ bₗ L N (φ ((k : ℝ) * τ)) - (seq k).phi) ≤
          C * (τ ^ 2 + (meshSize L N) ^ 2)) ∧
        (l2Norm L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ)) - (seq k).pTilde) +
            l2Norm L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ)) - (seq k).nTilde) ≤
          C * (τ ^ 2 + (meshSize L N) ^ 2)) := by
  obtain ⟨hf_h, hfh_pos, Cfac, hCfac, hfac⟩ := exists_factor_bounds hL hT hsol
    (hp.mono (by omega) (by omega)) (hn.mono (by omega) (by omega)) (hφ.mono (by omega) (by omega))
  obtain ⟨ht_h, hth_pos, Ctr, hCtr, htrunc⟩ := lemma_local_truncation hL hT hsol hp hn hφ
  obtain ⟨B, hB, τ₀, hτ₀, h₁, hh₁, Cind, hCind, hind⟩ :=
    theorem_l2_induction hL hT hC₀ hsol hp hn hφ
  set h_eps := Real.sqrt (1 / (2 * Cfac)); set S_ind := Real.sqrt (Cind * Real.exp (Cind * T))
  set C_lap := 2 * S_ind + Ctr; set C_sob := (L⁻¹ + 2) * (L ^ 2 + 1)
  set C := max (3 * S_ind + 4 * Cfac * L * B) (max C_lap (C_sob * C_lap + Cfac))
  refine ⟨τ₀, hτ₀, min (min h₁ hf_h) (min ht_h h_eps),
    lt_min (lt_min hh₁ hfh_pos) (lt_min hth_pos (Real.sqrt_pos.mpr (by positivity))), C,
    lt_of_lt_of_le (by positivity : 0 < 3 * S_ind + 4 * Cfac * L * B) (le_max_left _ _),
    fun N _ τ hτ hτlt hhlt hcfl k hkT ↦ ?_⟩
  set h := meshSize L N; set tk := (k : ℝ) * τ
  set seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
  have hh1 : h < h₁ := (hhlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hhf : h < hf_h := (hhlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hht : h < ht_h := (hhlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hhe : h < h_eps := (hhlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hCfh2 : Cfac * h ^ 2 ≤ 1 / 2 := by
    have hsq : h ^ 2 ≤ 1 / (2 * Cfac) := by
      rw [← Real.sq_sqrt (show 0 ≤ 1 / (2 * Cfac) by positivity)]
      nlinarith [meshSize_pos (N := N) hL]
    exact (mul_le_mul_of_nonneg_left hsq hCfac.le).trans_eq (by field_simp [hCfac.ne'])
  have hfacN := hfac N hhf; have hft := hfacN.2.1 tk ⟨by positivity, hkT⟩
  have hp0 := (hfacN.2.1 0 ⟨le_rfl, hT.le⟩).1; have hn0 := (hfacN.2.1 0 ⟨le_rfl, hT.le⟩).2.1
  have heP : |epsP aₗ bₗ L N p n tk| ≤ Cfac * h ^ 2 := by
    linarith [hft.2.2.2.2, abs_nonneg (epsN aₗ bₗ L N p n tk), abs_nonneg (epsPhi aₗ bₗ L N φ tk)]
  have heN : |epsN aₗ bₗ L N p n tk| ≤ Cfac * h ^ 2 := by
    linarith [hft.2.2.2.2, abs_nonneg (epsP aₗ bₗ L N p n tk), abs_nonneg (epsPhi aₗ bₗ L N φ tk)]
  have hePhi : |epsPhi aₗ bₗ L N φ tk| ≤ Cfac * h ^ 2 := by
    linarith [hft.2.2.2.2, abs_nonneg (epsP aₗ bₗ L N p n tk), abs_nonneg (epsN aₗ bₗ L N p n tk)]
  obtain ⟨href_k, _, herr_k⟩ := hind N τ hτ hτlt hh1 hcfl k hkT
  have herrT : errL2SumSq aₗ bₗ L N τ p n k + gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) ^ 2 ≤
      (S_ind * (τ ^ 2 + h ^ 2)) ^ 2 := by
    dsimp only [S_ind]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact herr_k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hkT hCind.le])) hCind.le)
      (sq_nonneg _))
  rcases errL2_components_le_of_sumSq (by positivity) herrT with ⟨hep, hen, hepT, henT, hephi⟩
  have hP_inf : lInfNorm N (refP aₗ bₗ L N p n tk) ≤ B := by
    linarith [href_k, lInfNorm_nonneg N (refN aₗ bₗ L N p n tk),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ tk)]
  have hN_inf : lInfNorm N (refN aₗ bₗ L N p n tk) ≤ B := by
    linarith [href_k, lInfNorm_nonneg N (refP aₗ bₗ L N p n tk),
      gradLInfNorm_nonneg L N (refPhi aₗ bₗ L N φ tk)]
  have hlap_err : l2Norm L N (laplacianH L N (errL2Phi aₗ bₗ L N τ p n φ k)) ≤
      C_lap * (τ ^ 2 + h ^ 2) := by
    rw [← l2Norm_neg L N, errL2_poisson_eq hL hp0 hn0 k]
    dsimp only [C_lap]
    have hle_sq : h ^ 2 ≤ τ ^ 2 + h ^ 2 := le_add_of_nonneg_left (sq_nonneg τ)
    linarith [(htrunc N hht τ hτ).1 k hkT,
      mul_le_mul_of_nonneg_left hle_sq hCtr.le,
      l2Norm_add_le L N (errL2P aₗ bₗ L N τ p n k - errL2N aₗ bₗ L N τ p n k)
        (truncPhi aₗ bₗ L N p n φ tk),
      l2Norm_sub_le L N (errL2P aₗ bₗ L N τ p n k) (errL2N aₗ bₗ L N τ p n k)]
  have hC1 : (3 * S_ind + 4 * Cfac * L * B) * (τ ^ 2 + h ^ 2) ≤ C * (τ ^ 2 + h ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hC2 : C_lap * (τ ^ 2 + h ^ 2) ≤ C * (τ ^ 2 + h ^ 2) :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hC3 : (C_sob * C_lap + Cfac) * (τ ^ 2 + h ^ 2) ≤ C * (τ ^ 2 + h ^ 2) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · have hP := unbias_l2_interp_sub_le (τ := τ) p tk (epsP aₗ bₗ L N p n tk) (seq k).p
      hL hCfac hB heP (heP.trans hCfh2) hP_inf
    have hN := unbias_l2_interp_sub_le (τ := τ) n tk (epsN aₗ bₗ L N p n tk) (seq k).n
      hL hCfac hB heN (heN.trans hCfh2) hN_inf
    rw [show gradL2Norm L N (interpGrid aₗ bₗ L N (φ tk) - (seq k).phi) =
        gradL2Norm L N (errL2Phi aₗ bₗ L N τ p n φ k) by
      rw [errL2Phi_def, gradL2Norm_def, gradL2Norm_def, gradL2Inner_def, gradL2Inner_def,
        diffBwdX_sub, diffBwdX_sub, diffBwdY_sub, diffBwdY_sub, diffBwdX_refPhi, diffBwdY_refPhi]]
    change l2Norm L N _ ≤ l2Norm L N (errL2P aₗ bₗ L N τ p n k) + _ at hP
    change l2Norm L N _ ≤ l2Norm L N (errL2N aₗ bₗ L N τ p n k) + _ at hN; linarith
  · rw [show laplacianH L N (interpGrid aₗ bₗ L N (φ tk) - (seq k).phi) =
      laplacianH L N (errL2Phi aₗ bₗ L N τ p n φ k) by
        rw [errL2Phi_def, laplacianH_sub, laplacianH_sub, laplacianH_refPhi]]; linarith
  · have hrefPhi : refPhi aₗ bₗ L N φ tk = interpGrid aₗ bₗ L N (φ tk) -
        epsPhi aₗ bₗ L N φ tk • constOne N := rfl
    rw [show interpGrid aₗ bₗ L N (φ tk) - (seq k).phi = errL2Phi aₗ bₗ L N τ p n φ k +
        epsPhi aₗ bₗ L N φ tk • constOne N by
      rw [errL2Phi_def, hrefPhi]; ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring]
    have htri :=
      lInfNorm_add_le N (errL2Phi aₗ bₗ L N τ p n φ k) (epsPhi aₗ bₗ L N φ tk • constOne N)
    have hsob := lInfNorm_le_of_isMeanZero_laplacianH (L := L) hL
      (errL2Phi_isMeanZero (aₗ := aₗ) (bₗ := bₗ) (N := N) (τ := τ) (p := p) (n := n) (φ := φ)
        hL k)
    have hconst : lInfNorm N (epsPhi aₗ bₗ L N φ tk • constOne N) = |epsPhi aₗ bₗ L N φ tk| := by
      rw [lInfNorm_smul, show lInfNorm N (constOne N) = 1 from le_antisymm
        (Finset.sup'_le _ _ fun _ _ ↦ by simp)
        (by simpa using abs_apply_le_lInfNorm N (constOne N) (0, 0)), mul_one]
    have hsob_bd := mul_le_mul_of_nonneg_left hlap_err (show 0 ≤ C_sob by positivity)
    dsimp only [C_sob] at hsob_bd hC3
    linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg τ) :
      h ^ 2 ≤ τ ^ 2 + h ^ 2) hCfac.le]
  · have hP := unbias_l2_interp_sub_le (τ := τ) p tk (epsP aₗ bₗ L N p n tk) (seq k).pTilde
      hL hCfac hB heP (heP.trans hCfh2) hP_inf
    have hN := unbias_l2_interp_sub_le (τ := τ) n tk (epsN aₗ bₗ L N p n tk) (seq k).nTilde
      hL hCfac hB heN (heN.trans hCfh2) hN_inf
    change l2Norm L N _ ≤ l2Norm L N (errL2PTilde aₗ bₗ L N τ p n k) + _ at hP
    change l2Norm L N _ ≤ l2Norm L N (errL2NTilde aₗ bₗ L N τ p n k) + _ at hN
    linarith [show 0 ≤ S_ind * (τ ^ 2 + h ^ 2) by positivity]

/-- **Theorem 3.1**: Second-order discrete $L^2$ convergence of the CNFDP
scheme for ion concentrations and discrete $H^1$ semi-norm convergence for the electric potential
under Assumption (A) and the mild CFL condition $\tau \le C_0 h$. -/
theorem theorem_main_l2_convergence {aₗ bₗ L T C₀ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hC₀ : 0 < C₀) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 4 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 4 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize L N < h₀ → τ ≤ C₀ * meshSize L N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ T →
        let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
        l2Norm L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ)) - (seq k).p) +
          l2Norm L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ)) - (seq k).n) +
          gradL2Norm L N (interpGrid aₗ bₗ L N (φ ((k : ℝ) * τ)) - (seq k).phi) ≤
          C * (τ ^ 2 + (meshSize L N) ^ 2) := by
  obtain ⟨τ₀, hτ₀, h₀, hh₀, C, hC, hall⟩ := errL2_all_estimates hL hT hC₀ hsol hp hn hφ
  exact ⟨τ₀, hτ₀, h₀, hh₀, C, hC, fun N _ τ hτ hτlt hhlt hcfl k hkT ↦
    (hall N τ hτ hτlt hhlt hcfl k hkT).1⟩

/-- **Remark 3.5**: Under the hypotheses of Theorem 3.1, the CNFDP scheme
simultaneously satisfies the discrete Laplacian, discrete $L^\infty$ potential, and intermediate
predictor $L^2$ error estimates of order $O(\tau^2 + h^2)$. -/
theorem remark_l2_additional_estimates {aₗ bₗ L T C₀ : ℝ} {p n φ : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hC₀ : 0 < C₀) (hsol : IsPeriodicPNPSolution aₗ bₗ L T p n φ)
    (hp : IsPeriodicTimeSpaceSmooth L T 3 4 p) (hn : IsPeriodicTimeSpaceSmooth L T 3 4 n)
    (hφ : IsPeriodicTimeSpaceSmooth L T 3 4 φ) :
    ∃ τ₀ > 0, ∃ h₀ > 0, ∃ C > 0, ∀ (N : ℕ) [NeZero N] (τ : ℝ),
      0 < τ → τ < τ₀ → meshSize L N < h₀ → τ ≤ C₀ * meshSize L N →
      ∀ k : ℕ, (k : ℝ) * τ ≤ T →
        let seq := cnfdpSeq L N τ (interpGrid aₗ bₗ L N (p 0)) (interpGrid aₗ bₗ L N (n 0))
        l2Norm L N (laplacianH L N (interpGrid aₗ bₗ L N (φ ((k : ℝ) * τ)) - (seq k).phi)) ≤
            C * (τ ^ 2 + (meshSize L N) ^ 2) ∧
        lInfNorm N (interpGrid aₗ bₗ L N (φ ((k : ℝ) * τ)) - (seq k).phi) ≤
            C * (τ ^ 2 + (meshSize L N) ^ 2) ∧
        l2Norm L N (interpGrid aₗ bₗ L N (p ((k : ℝ) * τ)) - (seq k).pTilde) +
            l2Norm L N (interpGrid aₗ bₗ L N (n ((k : ℝ) * τ)) - (seq k).nTilde) ≤
            C * (τ ^ 2 + (meshSize L N) ^ 2) := by
  obtain ⟨τ₀, hτ₀, h₀, hh₀, C, hC, hall⟩ := errL2_all_estimates hL hT hC₀ hsol hp hn hφ
  exact ⟨τ₀, hτ₀, h₀, hh₀, C, hC, fun N _ τ hτ hτlt hhlt hcfl k hkT ↦
    (hall N τ hτ hτlt hhlt hcfl k hkT).2⟩

end MainTheorem

end Papers.arxiv_2403_04291
