module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar, "Attention with Markov:
   A Framework for Principled Analysis of Transformers via Markov Chains", arXiv:2402.04161
   (v2), https://arxiv.org/abs/2402.04161. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2402_04161.GlobalMinima
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Local Optima, Hessians, and Saddle Points for Single-Layer Transformers

This module formalizes Section 4 (`firstorder.tex`) and Appendix B (`proofs.tex:206-432`) of the
source paper:

1. Construction of `localMinTied` ($\boldsymbol{\theta}_{\pi}$) and `localMinUntied`
   ($\bar{\boldsymbol{\theta}}_{\pi}$), properties (ii)--(iv), and Remark 2 (mutual-information
   optimality gap `entropyRate p q < tiedLoss p q θπ`).
2. Weight-tied Hessian $\mathbf{H}_{\alpha}$, block-diagonal $\mathbf{H}_{\pi}$, Schur
   complement covariance identity, positive-definiteness of
   $\mathbf{H}_{\alpha}$ for $p + q > 1$, and spectral coercivity.
3. Theorem 2 (`thm:localmin_tie`): uniform second-order Taylor proof of
   `IsLocalMin (tiedLoss p q) θπ` valid even at ReLU kinks, plus a counterexample showing
   $\nabla L(\boldsymbol{\theta}_{\pi} + \varepsilon \mathbf{d})$ can fail to exist along a
   unit ray for every $\varepsilon > 0$.
4. Theorem 3 (`thm:localmin_notie`): untied Hessian $\mathbf{H}_{\alpha}^{\mathrm{untied}}$,
   Schur-complement indefiniteness, and direct stationary saddle-point proof
   (`HasGradientAt ... 0`, `¬ IsLocalMin`, `¬ IsLocalMax`) for $d > 0$ and $p + q > 1$.
5. Joint intended-domain non-vacuity witness (`N = d = m = r = 2`, `p = q = 3/4`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The contradiction argument for Theorem 2 (`proofs.tex:346-374`) claims non-local-minimality gives
strict decrease along a ray $0 < \varepsilon \le \varepsilon_0$ and invokes
$\nabla L(\boldsymbol{\theta}_{\pi} + \varepsilon \mathbf{d})$ along that ray, which fails at
ReLU kinks $(\mathbf{W}_1 \mathbf{p}_n)_j = 0$ (`not_differentiableAt_tiedLoss_along_unit_ray`);
we prove Theorem 2 directly via uniform second-order Taylor bounds. Theorem 3 (`firstorder.tex:
101-104`, `proofs.tex:381-432`) requires $d \ge 1$ for nonempty off-diagonal $(p + q - 1)
\mathbf{I}_d$ blocks; we prove full indefiniteness (`untiedHessianAlpha_indefinite`) and strict
directional decrease (`not_isLocalMin_untiedLoss_localMinUntied`).
-/

public section

namespace Papers.arxiv_2402_04161

open Real BigOperators InnerProductSpace Matrix
open scoped Gradient Matrix Topology ComplexOrder

/-! ### 1. Construction of `localMinTied` ($\boldsymbol{\theta}_\pi$) and `localMinUntied` -/

/-- Explicit weight-tied unigram critical point
$\boldsymbol{\theta}_\pi = (\mathbf{e} = \mathbf{a} = 0, \{\mathbf{p}_n\}_{n=1}^N,$
$\mathbf{W}_O = 0, \mathbf{W}_K, \mathbf{W}_Q, \mathbf{W}_V, \mathbf{W}_2 = 0, \mathbf{W}_1,$
$b = \log(p/q))$ (`proofs.tex:214`). -/
noncomputable def localMinTied (p q : ℝ) {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    TiedWeights N d m r :=
  ⟨0, pVec, 0, W_K, W_Q, W_V, 0, W_1, Real.log (p / q)⟩

/-- Unfolding lemma for `localMinTied`. -/
theorem localMinTied_def (p q : ℝ) {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    localMinTied p q pVec W_K W_Q W_V W_1 =
      ⟨0, pVec, 0, W_K, W_Q, W_V, 0, W_1, Real.log (p / q)⟩ := by rfl

section LocalMinAccessors
variable (p q : ℝ) {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
  (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ)

@[simp] theorem localMinTied_a : (localMinTied p q pVec W_K W_Q W_V W_1).a = 0 := by rfl
@[simp] theorem localMinTied_p : (localMinTied p q pVec W_K W_Q W_V W_1).p = pVec := by rfl
@[simp] theorem localMinTied_W_O : (localMinTied p q pVec W_K W_Q W_V W_1).W_O = 0 := by rfl
@[simp] theorem localMinTied_W_K : (localMinTied p q pVec W_K W_Q W_V W_1).W_K = W_K := by rfl
@[simp] theorem localMinTied_W_Q : (localMinTied p q pVec W_K W_Q W_V W_1).W_Q = W_Q := by rfl
@[simp] theorem localMinTied_W_V : (localMinTied p q pVec W_K W_Q W_V W_1).W_V = W_V := by rfl
@[simp] theorem localMinTied_W_2 : (localMinTied p q pVec W_K W_Q W_V W_1).W_2 = 0 := by rfl
@[simp] theorem localMinTied_W_1 : (localMinTied p q pVec W_K W_Q W_V W_1).W_1 = W_1 := by rfl
@[simp] theorem localMinTied_b :
    (localMinTied p q pVec W_K W_Q W_V W_1).b = Real.log (p / q) := by rfl
theorem localMinTied_e : (localMinTied p q pVec W_K W_Q W_V W_1).e = 0 := by
  rw [TiedWeights.e_eq_a, localMinTied_a]

end LocalMinAccessors

/-- Canonical untied extension $\bar{\boldsymbol{\theta}}_\pi = (\boldsymbol{\theta}_\pi,
\mathbf{a}_\pi)$ (`firstorder.tex:103`). -/
noncomputable def localMinUntied (p q : ℝ) {N d m r : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) : UntiedWeights N d m r :=
  (localMinTied p q pVec W_K W_Q W_V W_1).toUntied

/-- Unfolding lemma for `localMinUntied`. -/
theorem localMinUntied_def (p q : ℝ) {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    localMinUntied p q pVec W_K W_Q W_V W_1 =
      (localMinTied p q pVec W_K W_Q W_V W_1).toUntied := by rfl

section LocalMinUntiedAccessors
variable (p q : ℝ) {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
  (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ)

@[simp] theorem localMinUntied_e : (localMinUntied p q pVec W_K W_Q W_V W_1).e = 0 := by
  rw [localMinUntied_def, TiedWeights.toUntied_e, localMinTied_a]
@[simp] theorem localMinUntied_p : (localMinUntied p q pVec W_K W_Q W_V W_1).p = pVec := by
  rw [localMinUntied_def, TiedWeights.toUntied_p, localMinTied_p]
@[simp] theorem localMinUntied_W_O : (localMinUntied p q pVec W_K W_Q W_V W_1).W_O = 0 := by
  rw [localMinUntied_def, TiedWeights.toUntied_W_O, localMinTied_W_O]
@[simp] theorem localMinUntied_W_K : (localMinUntied p q pVec W_K W_Q W_V W_1).W_K = W_K := by
  rw [localMinUntied_def, TiedWeights.toUntied_W_K, localMinTied_W_K]
@[simp] theorem localMinUntied_W_Q : (localMinUntied p q pVec W_K W_Q W_V W_1).W_Q = W_Q := by
  rw [localMinUntied_def, TiedWeights.toUntied_W_Q, localMinTied_W_Q]
@[simp] theorem localMinUntied_W_V : (localMinUntied p q pVec W_K W_Q W_V W_1).W_V = W_V := by
  rw [localMinUntied_def, TiedWeights.toUntied_W_V, localMinTied_W_V]
@[simp] theorem localMinUntied_W_2 : (localMinUntied p q pVec W_K W_Q W_V W_1).W_2 = 0 := by
  rw [localMinUntied_def, TiedWeights.toUntied_W_2, localMinTied_W_2]
@[simp] theorem localMinUntied_W_1 : (localMinUntied p q pVec W_K W_Q W_V W_1).W_1 = W_1 := by
  rw [localMinUntied_def, TiedWeights.toUntied_W_1, localMinTied_W_1]
@[simp] theorem localMinUntied_b :
    (localMinUntied p q pVec W_K W_Q W_V W_1).b = Real.log (p / q) := by
  rw [localMinUntied_def, TiedWeights.toUntied_b, localMinTied_b]
@[simp] theorem localMinUntied_a : (localMinUntied p q pVec W_K W_Q W_V W_1).a = 0 := by
  rw [localMinUntied_def, TiedWeights.toUntied_a, localMinTied_a]

end LocalMinUntiedAccessors

/-! ### 2. Properties (ii)--(iv) and Remark 2 -/

/-- Theorem 2(ii): At $\boldsymbol{\theta}_\pi$, the prediction probability equals the marginal
stationary probability $\pi_1 = p / (p + q)$ uniformly across all histories and positions. -/
theorem tiedPredProb_localMinTied {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ)
    (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb (localMinTied p q pVec W_K W_Q W_V W_1) x n = stationaryDist p q 1 := by
  rw [tiedPredProb_of_a_zero (localMinTied_a p q pVec W_K W_Q W_V W_1), localMinTied_b,
    sigmoid_log_div hp₀ hq₀, stationaryDist_one]

/-- Theorem 3(ii): At $\bar{\boldsymbol{\theta}}_\pi$, the untied prediction probability equals
the marginal stationary probability $\pi_1$. -/
theorem predProb_localMinUntied {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ)
    (x : Fin N → Fin 2) (n : Fin N) :
    predProb (localMinUntied p q pVec W_K W_Q W_V W_1) x n = stationaryDist p q 1 := by
  simpa [localMinUntied_def, ← tiedPredProb_eq] using
    tiedPredProb_localMinTied hp₀ hq₀ pVec W_K W_Q W_V W_1 x n

/-- Theorem 3(iii): The untied loss at $\bar{\boldsymbol{\theta}}_\pi$ equals the marginal
stationary entropy $H(\boldsymbol{\pi})$. -/
theorem untiedLoss_localMinUntied {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    untiedLoss p q (localMinUntied p q pVec W_K W_Q W_V W_1) = stationaryEntropy p q := by
  have hpq : p + q ≠ 0 := ne_of_gt (add_pos hp₀ hq₀)
  rw [untiedLoss_def]
  have hterm (n : Fin N) : ∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
      (bitVal (x n.succ) * Real.log (predProb (localMinUntied p q pVec W_K W_Q W_V W_1)
        (initSeq x) n) + (1 - bitVal (x n.succ)) * Real.log (1 - predProb
        (localMinUntied p q pVec W_K W_Q W_V W_1) (initSeq x) n)) = -stationaryEntropy p q := by
    simp_rw [predProb_localMinUntied hp₀ hq₀ pVec W_K W_Q W_V W_1]
    rw [expect_single_time hpq n.succ (fun s ↦ bitVal s * Real.log (stationaryDist p q 1) +
      (1 - bitVal s) * Real.log (1 - stationaryDist p q 1)), Fin.sum_univ_two]
    simp only [Fin.isValue, bitVal_zero, bitVal_one, zero_mul, sub_zero, one_mul, zero_add,
      sub_self, add_zero, stationaryDist_one_sub_one hpq]
    rw [stationaryEntropy_def, Fin.sum_univ_two, Real.negMulLog, Real.negMulLog]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Theorem 2(iii): The weight-tied loss at $\boldsymbol{\theta}_\pi$ equals the marginal
stationary entropy $H(\boldsymbol{\pi})$. -/
theorem tiedLoss_localMinTied {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    tiedLoss p q (localMinTied p q pVec W_K W_Q W_V W_1) = stationaryEntropy p q := by
  rw [tiedLoss_def]; exact untiedLoss_localMinUntied hp₀ hq₀ hN pVec W_K W_Q W_V W_1

/-- Remark 2: The suboptimality gap between $L(\boldsymbol{\theta}_\pi) = H(\boldsymbol{\pi})$
and the entropy rate $H(x_{n+1} \mid x_n)$ equals the mutual information $I(x_n; x_{n+1})$. -/
theorem tiedLoss_localMinTied_sub_entropyRate {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    tiedLoss p q (localMinTied p q pVec W_K W_Q W_V W_1) - entropyRate p q =
      mutualInformation p q := by
  rw [tiedLoss_localMinTied hp₀ hq₀ hN, mutualInformation_def]

/-- Remark 2 (untied): The optimality gap at $\bar{\boldsymbol{\theta}}_\pi$ equals
$I(x_n; x_{n+1})$. -/
theorem untiedLoss_localMinUntied_sub_entropyRate {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    untiedLoss p q (localMinUntied p q pVec W_K W_Q W_V W_1) - entropyRate p q =
      mutualInformation p q := by
  rw [untiedLoss_localMinUntied hp₀ hq₀ hN, mutualInformation_def]

/-- Strict suboptimality of $\boldsymbol{\theta}_\pi$ relative to the entropy rate
$L_* = H(x_{n+1} \mid x_n)$ whenever $(p, q) \in (0, 1)^2$ and $p + q > 1$. -/
theorem entropyRate_lt_tiedLoss_localMinTied {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    entropyRate p q < tiedLoss p q (localMinTied p q pVec W_K W_Q W_V W_1) := by
  rw [tiedLoss_localMinTied hp₀ hq₀ hN]
  exact entropyRate_lt_stationaryEntropy_of_one_lt hp₀ hp₁ hq₀ hq₁ hpq

/-- Any global minimizer achieving `entropyRate p q` has strictly lower loss than
`localMinTied` when $p + q > 1$. -/
theorem tiedLoss_lt_tiedLoss_localMinTied_of_eq_entropyRate {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ)
    {θStar : TiedWeights N d m r} (hStar : tiedLoss p q θStar = entropyRate p q) :
    tiedLoss p q θStar < tiedLoss p q (localMinTied p q pVec W_K W_Q W_V W_1) :=
  hStar ▸ entropyRate_lt_tiedLoss_localMinTied hp₀ hp₁ hq₀ hq₁ hpq hN pVec W_K W_Q W_V W_1

/-- Direct suboptimality comparison against the explicit global minimum `globalMinTiedGt` from
Theorem 1 when $p + q > 1$. -/
theorem tiedLoss_globalMinTiedGt_lt_localMinTied {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    tiedLoss p q (globalMinTiedGt p q N d m r W_K W_Q W_V) <
      tiedLoss p q (localMinTied p q pVec W_K W_Q W_V W_1) :=
  tiedLoss_lt_tiedLoss_localMinTied_of_eq_entropyRate hp₀ hp₁ hq₀ hq₁ hpq hN pVec W_K W_Q W_V W_1
    (globalMinTiedGt_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq hN hd hr W_K W_Q W_V).2.2.1

/-- Theorem 2(iv): $\boldsymbol{\theta}_\pi$ is a stationary point (`HasGradientAt ... 0`). -/
theorem hasGradientAt_tiedLoss_localMinTied_zero {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    HasGradientAt (tiedLoss p q) 0 (localMinTied p q pVec W_K W_Q W_V W_1) :=
  hasGradientAt_tiedLoss_zero_of_a_zero (ne_of_gt (add_pos hp₀ hq₀))
    (localMinTied_a p q pVec W_K W_Q W_V W_1)
    (by rw [localMinTied_b, sigmoid_log_div hp₀ hq₀, stationaryDist_one])

/-- Theorem 2(iv) in Euclidean gradient notation: $\nabla L(\boldsymbol{\theta}_\pi) = 0$. -/
theorem gradient_tiedLoss_localMinTied_eq_zero {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    ∇ (tiedLoss p q) (localMinTied p q pVec W_K W_Q W_V W_1) = 0 :=
  (hasGradientAt_tiedLoss_localMinTied_zero hp₀ hq₀ pVec W_K W_Q W_V W_1).gradient

/-- Theorem 3(iv): $\bar{\boldsymbol{\theta}}_\pi$ is a stationary point
(`HasGradientAt ... 0`). -/
theorem hasGradientAt_untiedLoss_localMinUntied_zero {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    HasGradientAt (untiedLoss p q) 0 (localMinUntied p q pVec W_K W_Q W_V W_1) :=
  hasGradientAt_untiedLoss_zero_of_a_e_zero (ne_of_gt (add_pos hp₀ hq₀))
    (localMinUntied_a p q pVec W_K W_Q W_V W_1) (localMinUntied_e p q pVec W_K W_Q W_V W_1)
    (by rw [localMinUntied_b, sigmoid_log_div hp₀ hq₀, stationaryDist_one])

/-- Theorem 3(iv) in Euclidean gradient notation:
$\nabla L(\bar{\boldsymbol{\theta}}_\pi) = 0$. -/
theorem gradient_untiedLoss_localMinUntied_eq_zero {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    ∇ (untiedLoss p q) (localMinUntied p q pVec W_K W_Q W_V W_1) = 0 :=
  (hasGradientAt_untiedLoss_localMinUntied_zero hp₀ hq₀ pVec W_K W_Q W_V W_1).gradient

/-! ### 3. Hessian $\mathbf{H}_\alpha$, Schur Complement Covariance Identity, and Positivity -/

/-- Sample mean positional embedding $\mathbf{u} = \frac{1}{N}\sum_{n=1}^N \mathbf{p}_n$. -/
noncomputable def meanPosVec {N d : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (1 / (N : ℝ)) • ∑ n : Fin N, pVec n

theorem meanPosVec_def {N d : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    meanPosVec pVec = (1 / (N : ℝ)) • ∑ n : Fin N, pVec n := by rfl

/-- Coordinate evaluation of `meanPosVec`. -/
@[simp] theorem meanPosVec_apply {N d : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin d) : meanPosVec pVec i = (1 / (N : ℝ)) * ∑ n : Fin N, pVec n i := by
  simp [meanPosVec_def]

/-- Second-moment matrix $\frac{1}{N} \sum_{n=1}^N \mathbf{p}_n \mathbf{p}_n^\top$. -/
noncomputable def posSecondMomentMatrix {N d : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (N : ℝ)) • ∑ n : Fin N, Matrix.vecMulVec (pVec n) (pVec n)

/-- Sample covariance matrix $\mathrm{Cov}(\{\mathbf{p}_n\}_{n=1}^N) =
\frac{1}{N}\sum_{n=1}^N (\mathbf{p}_n - \mathbf{u})(\mathbf{p}_n - \mathbf{u})^\top$. -/
noncomputable def posCovMatrix {N d : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := (1 / (N : ℝ)) •
  ∑ n : Fin N, Matrix.vecMulVec (pVec n - meanPosVec pVec) (pVec n - meanPosVec pVec)

/-- The bottom-right block $\mathbf{V} = \frac{1}{N}\sum_{n=1}^N \mathbf{p}_n \mathbf{p}_n^\top
+ 2(p + q - 1)\mathbf{I}_d$ of $\mathbf{H}_\alpha$ (`proofs.tex:305`). -/
noncomputable def hessianAlphaV (p q : ℝ) {N d : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  posSecondMomentMatrix pVec + (2 * (p + q - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Reduced $(1 + d) \times (1 + d)$ weight-tied Hessian $\mathbf{H}_\alpha$ with respect to
$\boldsymbol{\alpha} = (b, \mathbf{a})$ at $\boldsymbol{\theta}_\pi$
(`proofs.tex:302`). -/
noncomputable def hessianAlpha (p q : ℝ) {N d : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  (stationaryDist p q 0 * stationaryDist p q 1) •
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit (meanPosVec pVec))
      (Matrix.replicateCol Unit (meanPosVec pVec)) (hessianAlphaV p q pVec)

/-- Full block-diagonal Hessian
$\mathbf{H}_\pi = \mathrm{diag}(\mathbf{H}_\alpha, 0)$ of `tiedLoss` at $\boldsymbol{\theta}_\pi$
(`proofs.tex:260, 316`). -/
noncomputable def fullHessianTied (p q : ℝ) (N d m r : ℕ)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix ((Unit ⊕ Fin d) ⊕ BackboneWeights.Idx N d m r)
      ((Unit ⊕ Fin d) ⊕ BackboneWeights.Idx N d m r) ℝ :=
  Matrix.fromBlocks (hessianAlpha p q pVec) 0 0 0

/-- The sample covariance matrix `posCovMatrix` is positive semidefinite. -/
theorem posSemidef_posCovMatrix {N d : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    (posCovMatrix pVec).PosSemidef :=
  Matrix.PosSemidef.smul (Matrix.posSemidef_sum Finset.univ fun n _ ↦
    Matrix.posSemidef_vecMulVec_self_star (fun i ↦ pVec n i - meanPosVec pVec i)) (by positivity)

/-- Identity relating second moment and sample covariance:
$\frac{1}{N}\sum_{n=1}^N \mathbf{p}_n \mathbf{p}_n^\top - \mathbf{u}\mathbf{u}^\top =
\mathrm{Cov}(\{\mathbf{p}_n\}_{n=1}^N)$. -/
theorem posSecondMomentMatrix_sub_vecMulVec_eq {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    posSecondMomentMatrix pVec - Matrix.vecMulVec (meanPosVec pVec) (meanPosVec pVec) =
      posCovMatrix pVec := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i j
  simp only [posSecondMomentMatrix, posCovMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.sub_apply, smul_eq_mul, meanPosVec_apply]
  set ui := (1 / (N : ℝ)) * ∑ k : Fin N, pVec k i; set uj := (1 / (N : ℝ)) * ∑ k : Fin N, pVec k j
  have hsi : ∑ n : Fin N, pVec n i = (N : ℝ) * ui := by dsimp [ui]; field_simp [hN_ne]
  have hsj : ∑ n : Fin N, pVec n j = (N : ℝ) * uj := by dsimp [uj]; field_simp [hN_ne]
  simp_rw [show ∀ n : Fin N, (pVec n i - ui) * (pVec n j - uj) = pVec n i * pVec n j -
      pVec n i * uj - ui * pVec n j + ui * uj from fun _ ↦ by ring, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, hsi, hsj]
  field_simp [hN_ne]; ring

/-- Schur-complement covariance identity (`proofs.tex:329-333`):
$\mathbf{V} - \mathbf{u}\mathbf{u}^\top = 2(p + q - 1)\mathbf{I}_d +
\mathrm{Cov}(\{\mathbf{p}_n\}_{n=1}^N)$. -/
theorem hessianAlphaV_sub_vecMulVec_eq (p q : ℝ) {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    hessianAlphaV p q pVec - Matrix.vecMulVec (meanPosVec pVec) (meanPosVec pVec) =
      (2 * (p + q - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) + posCovMatrix pVec := by
  rw [hessianAlphaV, add_sub_right_comm, posSecondMomentMatrix_sub_vecMulVec_eq hN pVec, add_comm]

/-- The Schur complement $\mathbf{V} - \mathbf{u}\mathbf{u}^\top$ is positive definite when
$N > 0$ and $p + q > 1$. -/
theorem hessianAlphaV_sub_vecMulVec_posDef {p q : ℝ} (hpq : 1 < p + q)
    {N d : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    (hessianAlphaV p q pVec - Matrix.vecMulVec (meanPosVec pVec) (meanPosVec pVec)).PosDef := by
  rw [hessianAlphaV_sub_vecMulVec_eq p q hN pVec]
  exact (Matrix.PosDef.one.smul (by linarith)).add_posSemidef (posSemidef_posCovMatrix pVec)

/-- Positive-definiteness of $\mathbf{H}_\alpha$ (`proofs.tex:324-334`) via Mathlib's Schur
complement criterion `Matrix.PosDef.fromBlocks₁₁`, `Matrix.det_fromBlocks_one₁₁`, and
`Matrix.PosSemidef.posDef_iff_det_ne_zero`. -/
theorem hessianAlpha_posDef {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (hpq : 1 < p + q)
    {N d : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    (hessianAlpha p q pVec).PosDef := by
  let B := Matrix.replicateRow Unit (meanPosVec pVec)
  have hBconj : Bᴴ = Matrix.replicateCol Unit (meanPosVec pVec) := by ext; rfl
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  have hS : (hessianAlphaV p q pVec - Bᴴ * (1 : Matrix Unit Unit ℝ)⁻¹ * B).PosDef := by
    rw [inv_one, Matrix.mul_one, show Bᴴ * B = Matrix.vecMulVec (meanPosVec pVec)
      (meanPosVec pVec) by rw [hBconj]; simp [B, Matrix.vecMulVec_eq Unit]]
    exact hessianAlphaV_sub_vecMulVec_posDef hpq hN pVec
  have hpsd := (Matrix.PosDef.fromBlocks₁₁ B _ Matrix.PosDef.one).mpr hS.posSemidef
  rw [hessianAlpha, ← hBconj]
  exact (hpsd.posDef_iff_det_ne_zero.mpr (by
    rw [Matrix.det_fromBlocks_one₁₁]; simpa [inv_one] using hS.det_pos.ne')).smul
    (mul_pos (stationaryDist_pos hp₀ hq₀ 0) (stationaryDist_pos hp₀ hq₀ 1))

private lemma fromBlocks_unit_quad {ι : Type*} [Fintype ι] (c vb : ℝ) (u w : ι → ℝ)
    (D : Matrix ι ι ℝ) :
    let v : Unit ⊕ ι → ℝ := Sum.elim (fun _ ↦ vb) w
    v ⬝ᵥ ((c • Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit u)
        (Matrix.replicateCol Unit u) D) *ᵥ v) =
      c * (vb ^ 2 + 2 * vb * (u ⬝ᵥ w) + w ⬝ᵥ (D *ᵥ w)) := by
  intro v
  have h1 : (fun _ : Unit ↦ vb) ⬝ᵥ ((1 : Matrix Unit Unit ℝ) *ᵥ (fun _ ↦ vb) +
      Matrix.replicateRow Unit u *ᵥ w) = vb ^ 2 + vb * (u ⬝ᵥ w) := by
    simp only [Matrix.one_mulVec, dotProduct, Fintype.sum_unique, Pi.add_apply,
      Matrix.replicateRow_mulVec_eq_const, Function.const_apply]; ring
  have h2 : w ⬝ᵥ (Matrix.replicateCol Unit u *ᵥ (fun _ ↦ vb)) = vb * (u ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.replicateCol_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.fromBlocks_mulVec,
    ← Sum.elim_comp_inl_inr v, Matrix.dotProduct_block]
  congr 1; simp only [v, Sum.elim_comp_inl, Sum.elim_comp_inr]; rw [h1, dotProduct_add, h2]; ring

private lemma dotProduct_posSecondMomentMatrix {N d : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) (va : EuclideanSpace ℝ (Fin d)) :
    (fun j : Fin d ↦ va j) ⬝ᵥ (posSecondMomentMatrix pVec *ᵥ (fun j ↦ va j)) =
      (1 / (N : ℝ)) * ∑ n : Fin N, ⟪pVec n, va⟫_ℝ ^ 2 := by
  simp only [posSecondMomentMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum, Matrix.vecMulVec_mulVec, op_smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm _ (pVec n)]; ring

private lemma avg_sq_add_inner {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) (vb : ℝ) (va : EuclideanSpace ℝ (Fin d)) :
    (1 / (N : ℝ)) * ∑ n : Fin N, (vb + ⟪pVec n, va⟫_ℝ) ^ 2 = vb ^ 2 +
      2 * vb * ⟪meanPosVec pVec, va⟫_ℝ + (1 / (N : ℝ)) * ∑ n : Fin N, ⟪pVec n, va⟫_ℝ ^ 2 := by
  have hm : ⟪meanPosVec pVec, va⟫_ℝ = (1 / (N : ℝ)) * ∑ n : Fin N, ⟪pVec n, va⟫_ℝ := by
    simp [meanPosVec_def, inner_smul_left, sum_inner]
  simp_rw [show ∀ n : Fin N, (vb + ⟪pVec n, va⟫_ℝ) ^ 2 =
    vb ^ 2 + 2 * vb * ⟪pVec n, va⟫_ℝ + ⟪pVec n, va⟫_ℝ ^ 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hm]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Exact quadratic form of $\mathbf{H}_\alpha$ on $\mathbf{v} = (v_b, \mathbf{v}_a) \in
\mathbb{R}^{1 + d}$ in terms of the positional embeddings $\mathbf{p}_n$. -/
theorem hessianAlpha_quadForm (p q : ℝ) {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) (vb : ℝ) (va : EuclideanSpace ℝ (Fin d)) :
    let v : Unit ⊕ Fin d → ℝ := Sum.elim (fun _ ↦ vb) (fun j ↦ va j)
    v ⬝ᵥ (hessianAlpha p q pVec *ᵥ v) =
      stationaryDist p q 0 * stationaryDist p q 1 *
        ((1 / (N : ℝ)) * ∑ n : Fin N, (vb + ⟪pVec n, va⟫_ℝ) ^ 2 +
          2 * (p + q - 1) * ‖va‖ ^ 2) := by
  intro v; rw [hessianAlpha, fromBlocks_unit_quad]
  have hdot : (meanPosVec pVec : Fin d → ℝ) ⬝ᵥ (fun j ↦ va j) = ⟪meanPosVec pVec, va⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [dotProduct]
  have hnorm : (fun j : Fin d ↦ va j) ⬝ᵥ (fun j ↦ va j) = ‖va‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [hdot, hessianAlphaV, Matrix.add_mulVec, dotProduct_add, dotProduct_posSecondMomentMatrix,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm,
    avg_sq_add_inner hN pVec vb va]; ring

/-- Covariance-form quadratic identity for $\mathbf{H}_\alpha$:
$\mathbf{v}^\top \mathbf{H}_\alpha \mathbf{v} = \pi_0 \pi_1 \left((v_b + \langle \mathbf{u},
\mathbf{v}_a\rangle)^2 + \frac{1}{N}\sum_n \langle \mathbf{p}_n - \mathbf{u},
\mathbf{v}_a\rangle^2 + 2(p+q-1)\|\mathbf{v}_a\|^2\right)$. -/
theorem hessianAlpha_quadForm_cov (p q : ℝ) {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) (vb : ℝ) (va : EuclideanSpace ℝ (Fin d)) :
    let v : Unit ⊕ Fin d → ℝ := Sum.elim (fun _ ↦ vb) (fun j ↦ va j)
    v ⬝ᵥ (hessianAlpha p q pVec *ᵥ v) =
      stationaryDist p q 0 * stationaryDist p q 1 *
        ((vb + ⟪meanPosVec pVec, va⟫_ℝ) ^ 2 +
          (1 / (N : ℝ)) * ∑ n : Fin N, ⟪pVec n - meanPosVec pVec, va⟫_ℝ ^ 2 +
          2 * (p + q - 1) * ‖va‖ ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only; rw [hessianAlpha_quadForm p q hN pVec vb va]; congr 1
  have hmean : ∑ n : Fin N, ⟪pVec n - meanPosVec pVec, va⟫_ℝ = 0 := by
    simp only [inner_sub_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, meanPosVec_def, inner_smul_left, sum_inner, starRingEnd_apply, star_trivial]
    field_simp [hN_ne]; ring
  simp_rw [show ∀ n : Fin N, (vb + ⟪pVec n, va⟫_ℝ) ^ 2 = (vb + ⟪meanPosVec pVec, va⟫_ℝ) ^ 2 +
      2 * (vb + ⟪meanPosVec pVec, va⟫_ℝ) * ⟪pVec n - meanPosVec pVec, va⟫_ℝ +
      ⟪pVec n - meanPosVec pVec, va⟫_ℝ ^ 2 from fun n ↦ by rw [inner_sub_left]; ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    hmean, mul_zero, add_zero]; field_simp [hN_ne]

/-- Spectral coercivity for any real positive-definite matrix on a nonempty finite index type:
there exists $\lambda_{\min} > 0$ such that
$\lambda_{\min} (\mathbf{v} \cdot \mathbf{v}) \le \mathbf{v} \cdot (M \mathbf{v})$. -/
theorem exists_pos_coercive_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : ι → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  let hH := hM.isHermitian; let lam_min := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
  refine ⟨lam_min, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i,
    fun v ↦ ?_⟩
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary; let w := (star U) *ᵥ v
  have hvU : v ᵥ* U = w := by
    dsimp only [w]; rw [show star U = Uᵀ from by ext; rfl, Matrix.mulVec_transpose]
  have hw_dot : w ⬝ᵥ w = v ⬝ᵥ v := by
    nth_rw 1 [← hvU]; rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]; dsimp only [U]
    rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
  have hquad : v ⬝ᵥ (M *ᵥ v) = ∑ i : ι, hH.eigenvalues i * (w i) ^ 2 := by
    conv_lhs => rw [show M = U * Matrix.diagonal hH.eigenvalues * star U by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, hvU]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc lam_min * (v ⬝ᵥ v) = ∑ i : ι, lam_min * (w i) ^ 2 := by
        simpa only [dotProduct, sq, Finset.mul_sum] using congr_arg (lam_min * ·) hw_dot.symm
    _ ≤ ∑ i : ι, hH.eigenvalues i * (w i) ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    _ = v ⬝ᵥ (M *ᵥ v) := hquad.symm

/-- Spectral coercivity of $\mathbf{H}_\alpha$: when $(p, q) \in (0, 1)^2$, $p + q > 1$, and
$N > 0$, there exists $\lambda > 0$ such that
$\lambda (v_b^2 + \|\mathbf{v}_a\|^2) \le \mathbf{v}^\top \mathbf{H}_\alpha \mathbf{v}$. -/
theorem hessianAlpha_coercive {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (hpq : 1 < p + q)
    {N d : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (vb : ℝ) (va : EuclideanSpace ℝ (Fin d)),
      let v : Unit ⊕ Fin d → ℝ := Sum.elim (fun _ ↦ vb) (fun j ↦ va j)
      lam * (vb ^ 2 + ‖va‖ ^ 2) ≤ v ⬝ᵥ (hessianAlpha p q pVec *ᵥ v) := by
  obtain ⟨lam, hlam, hcoerc⟩ :=
    exists_pos_coercive_of_posDef (hessianAlpha_posDef hp₀ hq₀ hpq hN pVec)
  refine ⟨lam, hlam, fun vb va ↦ ?_⟩
  have hvv : (Sum.elim (fun _ : Unit ↦ vb) (fun j : Fin d ↦ va j)) ⬝ᵥ
      (Sum.elim (fun _ : Unit ↦ vb) (fun j : Fin d ↦ va j)) = vb ^ 2 + ‖va‖ ^ 2 := by
    rw [Matrix.dotProduct_block, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  simpa only [hvv] using hcoerc (Sum.elim (fun _ ↦ vb) (fun j ↦ va j))

/-! ### 4. Theorem 2(i): Direct Uniform Second-Order Taylor Proof and Kink Erratum -/

private lemma abs_softmax_sub_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hfg : ∀ j ∈ s, |f j - g j| ≤ M) {i : ι} (hi : i ∈ s) :
    |s.softmax f i - s.softmax g i| ≤ 4 * M := by
  have hg0 := Finset.softmax_nonneg s g i
  by_cases hbig : 1 / 4 < M
  · have := Finset.softmax_nonneg s f i; have := Finset.softmax_le_one f hi
    have := Finset.softmax_le_one g hi; rw [abs_le]; constructor <;> linarith
  · have hM4 : M ≤ 1 / 4 := le_of_not_gt hbig
    have hpt_l (j) (hj : j ∈ s) : Real.exp (-M) * Real.exp (g j) ≤ Real.exp (f j) :=
      (Real.exp_add (-M) (g j)).symm ▸ Real.exp_le_exp.mpr
        (by linarith [(abs_le.mp (hfg j hj)).1])
    have hpt_h (j) (hj : j ∈ s) : Real.exp (f j) ≤ Real.exp M * Real.exp (g j) :=
      (Real.exp_add M (g j)).symm ▸ Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hfg j hj)).2])
    have hup : s.softmax f i ≤ Real.exp (2 * M) * s.softmax g i := by
      rw [Finset.softmax_apply, Finset.softmax_apply,
        show Real.exp (2 * M) = Real.exp M / Real.exp (-M) by rw [← Real.exp_sub]; ring_nf]
      exact (div_le_div₀ (by positivity) (hpt_h i hi)
        (mul_pos (Real.exp_pos _) (Finset.sum_exp_pos ⟨i, hi⟩ g))
        ((Finset.mul_sum s _ (Real.exp (-M))).le.trans (Finset.sum_le_sum hpt_l))).trans_eq
        (by ring)
    have hlow : Real.exp (-2 * M) * s.softmax g i ≤ s.softmax f i := by
      rw [Finset.softmax_apply, Finset.softmax_apply,
        show Real.exp (-2 * M) = Real.exp (-M) / Real.exp M by rw [← Real.exp_sub]; ring_nf]
      exact (div_le_div₀ (by positivity) (hpt_l i hi) (Finset.sum_exp_pos ⟨i, hi⟩ f)
        ((Finset.sum_le_sum hpt_h).trans_eq (Finset.mul_sum s _ (Real.exp M)).symm)).trans_eq'
        (by ring)
    have hexp_neg : 1 - 2 * M ≤ Real.exp (-2 * M) := by linarith [Real.add_one_le_exp (-2 * M)]
    have hexp_pos : Real.exp (2 * M) ≤ 1 + 4 * M := by
      rw [show Real.exp (2 * M) = (Real.exp (-2 * M))⁻¹ by rw [← Real.exp_neg]; ring_nf]
      exact (inv_anti₀ (by linarith) hexp_neg).trans
        (by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith)
    rw [abs_le]; constructor <;> nlinarith [(mul_le_mul_of_nonneg_right hexp_neg hg0).trans hlow,
      hup.trans (mul_le_mul_of_nonneg_right hexp_pos hg0), Finset.softmax_le_one g hi]

private lemma norm_matrix_toEuclideanLin_le {m₁ m₂ : ℕ} (M : Matrix (Fin m₁) (Fin m₂) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) (v : EuclideanSpace ℝ (Fin m₂)) :
    ‖M.toEuclideanLin v‖ ≤ (Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) * C) * ‖v‖ := by
  have hsq1 : ‖M.toEuclideanLin v‖ ^ 2 ≤ (∑ i : Fin m₁, ∑ j : Fin m₂, (M i j) ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq])
    simpa [EuclideanSpace.real_norm_sq_eq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v
  have hsum : ∑ i : Fin m₁, ∑ j : Fin m₂, (M i j) ^ 2 ≤
      (Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) * C) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ show (M i j) ^ 2 ≤ C ^ 2 by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2).trans_eq
      (by simp [mul_pow]; ring)
  exact (abs_le_of_sq_le_sq' ((hsq1.trans (mul_le_mul_of_nonneg_right hsum
    (sq_nonneg _))).trans_eq (by rw [mul_pow]; ring)) (by positivity)).2

private lemma norm_reluVec_sub_le {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) :
    ‖reluVec u - reluVec v‖ ≤ ‖u - v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, reluVec_apply, ← sq_abs (relu (u i) - relu (v i)),
    ← sq_abs (u i - v i)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rcases le_total (u i) 0 with hu | hu <;> rcases le_total (v i) 0 with hv | hv
  · rw [relu_of_nonpos hu, relu_of_nonpos hv, sub_self, abs_zero]; exact abs_nonneg _
  · rw [relu_of_nonpos hu, relu_of_nonneg hv, zero_sub, abs_neg, abs_of_nonneg hv]
    exact (by linarith : v i ≤ -(u i - v i)).trans (neg_le_abs _)
  · rw [relu_of_nonneg hu, relu_of_nonpos hv, sub_zero, abs_of_nonneg hu]
    exact (by linarith : u i ≤ u i - v i).trans (le_abs_self _)
  · rw [relu_of_nonneg hu, relu_of_nonneg hv]

private lemma norm_reluVec_le {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) : ‖reluVec u‖ ≤ ‖u‖ := by
  simpa only [show reluVec (0 : EuclideanSpace ℝ (Fin r)) = 0 by ext i; simp [reluVec_apply],
    sub_zero] using norm_reluVec_sub_le u 0

private lemma inv_sqrt_nat_abs_le_one (d : ℕ) : |(Real.sqrt (d : ℝ))⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rcases Nat.eq_zero_or_pos d with rfl | hd <;>
    [norm_num; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hd))]

private lemma tiedFfOut_perturbation_bounds {p q : ℝ} {N d m r : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θπ := localMinTied p q pVec W_K W_Q W_V W_1
    ∃ C_ff C_β : ℝ, 0 ≤ C_ff ∧ 0 ≤ C_β ∧ ∀ (Δ : TiedWeights N d m r), ‖Δ‖ ≤ 1 →
      let θ := θπ + Δ
      let θ₀ : TiedWeights N d m r :=
        ⟨0, θ.p, θ.W_O, θ.W_K, θ.W_Q, θ.W_V, θ.W_2, θ.W_1, θ.b⟩
      (∀ (x : Fin N → Fin 2) (n : Fin N),
        ‖tiedFfOut θ x n - tiedFfOut θ₀ x n - bitVal (x n) • Δ.a‖ ≤ C_ff * ‖Δ‖ * ‖Δ.a‖) ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), ‖tiedFfOut θ₀ x n - pVec n‖ ≤ C_β * ‖Δ‖) := by
  intro θπ; let R₀ := 1 + ‖θπ‖; let R := R₀ + Real.sqrt ((m : ℝ) * d) * (Real.sqrt 2 * R₀)
  let C_sum : ℝ := (N : ℝ) * 8 * R ^ 3 * (R + 1) ^ 2 + R
  let C_ff := C_sum + R * (1 + C_sum); let C_β := 1 + R ^ 2 + R * (R + 1 + R ^ 2)
  have hR₀_le_R : R₀ ≤ R := le_add_of_nonneg_right (by dsimp [R₀]; positivity)
  have hR_pos : 0 < R := lt_of_lt_of_le (by dsimp [R₀]; positivity) hR₀_le_R
  refine ⟨C_ff, C_β, by dsimp [C_ff, C_sum]; positivity, by dsimp [C_β]; positivity,
    fun Δ hΔ ↦ ?_⟩
  let θ := θπ + Δ; let θ₀ : TiedWeights N d m r :=
    ⟨0, θ.p, θ.W_O, θ.W_K, θ.W_Q, θ.W_V, θ.W_2, θ.W_1, θ.b⟩
  let ψ := θ.toUntied; let ψ₀ := θ₀.toUntied
  have hθ_norm : ‖θ‖ ≤ R₀ := (norm_add_le θπ Δ).trans (by dsimp [R₀]; linarith)
  have hθ_R : ‖θ‖ ≤ R := hθ_norm.trans hR₀_le_R
  have hθu_norm : ‖ψ‖ ≤ Real.sqrt 2 * R₀ :=
    θ.norm_toUntied_le.trans (mul_le_mul_of_nonneg_left hθ_norm (Real.sqrt_nonneg 2))
  have ⟨ha_eq, hWO_eq, hW2_eq⟩ : θ.a = Δ.a ∧ θ.W_O = Δ.W_O ∧ θ.W_2 = Δ.W_2 := by simp [θ, θπ]
  have hW {M : Matrix (Fin m) (Fin d) ℝ} (hM : ∀ i j, |M i j| ≤ ‖ψ‖) (v) :
      ‖M.toEuclideanLin v‖ ≤ R * ‖v‖ :=
    (norm_matrix_toEuclideanLin_le M (by positivity) (fun i j ↦ (hM i j).trans hθu_norm) v).trans
      (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith [norm_nonneg θπ]) (norm_nonneg v))
  have hWK := hW (by simpa only [ψ, TiedWeights.toUntied_W_K] using ψ.abs_W_K_apply_le)
  have hWQ := hW (by simpa only [ψ, TiedWeights.toUntied_W_Q] using ψ.abs_W_Q_apply_le)
  have hWV := hW (by simpa only [ψ, TiedWeights.toUntied_W_V] using ψ.abs_W_V_apply_le)
  have hW1 (v) : ‖θ.W_1.toEuclideanLin v‖ ≤ R * ‖v‖ :=
    (θ.norm_W_1_toEuclideanLin_le v).trans (mul_le_mul_of_nonneg_right hθ_R (norm_nonneg v))
  have hbit (b : Fin 2) (v : EuclideanSpace ℝ (Fin d)) : ‖bitVal b • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bitVal_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (bitVal_le_one _)
  have hembed_sub (x i) : embedVec ψ x i - embedVec ψ₀ x i = bitVal (x i) • Δ.a := by
    dsimp [ψ, ψ₀, θ₀]; simp [embedVec_def, ha_eq]
  have hembed_θ (x i) : ‖embedVec ψ x i‖ ≤ R + 1 := by
    dsimp [ψ]; rw [embedVec_def, TiedWeights.toUntied_e, TiedWeights.toUntied_p, ha_eq]
    exact (norm_add_le _ _).trans (by linarith [hbit (x i) Δ.a, θ.norm_p_apply_le i, Δ.norm_a_le])
  have hembed_θ₀ (x i) : ‖embedVec ψ₀ x i‖ ≤ R := by
    dsimp [ψ₀, θ₀]; simp only [embedVec_def, TiedWeights.toUntied_e, TiedWeights.toUntied_p,
      smul_zero, zero_add]; exact (θ.norm_p_apply_le i).trans hθ_R
  have hM_diff {M : Matrix (Fin m) (Fin d) ℝ} (hM : ∀ v, ‖M.toEuclideanLin v‖ ≤ R * ‖v‖) (x i) :
      ‖M.toEuclideanLin (embedVec ψ x i) - M.toEuclideanLin (embedVec ψ₀ x i)‖ ≤ R * ‖Δ.a‖ := by
    rw [← map_sub, hembed_sub]; exact (hM _).trans (by gcongr; exact hbit (x i) Δ.a)
  have hM_norm {M : Matrix (Fin m) (Fin d) ℝ} (hM : ∀ v, ‖M.toEuclideanLin v‖ ≤ R * ‖v‖)
      {φ : UntiedWeights N d m r} (hφ : ∀ x i, ‖embedVec φ x i‖ ≤ R + 1) (x i) :
      ‖M.toEuclideanLin (embedVec φ x i)‖ ≤ R * (R + 1) :=
    (hM _).trans (mul_le_mul_of_nonneg_left (hφ x i) hR_pos.le)
  have hscore_diff (x : Fin N → Fin 2) (n i : Fin N) :
      |attScore ψ x n i - attScore ψ₀ x n i| ≤ 2 * R ^ 2 * (R + 1) * ‖Δ.a‖ := by
    rw [attScore_def, attScore_def, ← sub_div, div_eq_mul_inv, abs_mul]
    have h2 : |⟪queryVec ψ x n, keyVec ψ x i⟫_ℝ - ⟪queryVec ψ₀ x n, keyVec ψ₀ x i⟫_ℝ| ≤
        2 * R ^ 2 * (R + 1) * ‖Δ.a‖ := by
      rw [show ⟪queryVec ψ x n, keyVec ψ x i⟫_ℝ - ⟪queryVec ψ₀ x n, keyVec ψ₀ x i⟫_ℝ =
          ⟪queryVec ψ x n - queryVec ψ₀ x n, keyVec ψ x i⟫_ℝ +
          ⟪queryVec ψ₀ x n, keyVec ψ x i - keyVec ψ₀ x i⟫_ℝ by
        rw [inner_sub_left, inner_sub_right]; ring]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (by simpa [ψ, ψ₀, queryVec_def] using hM_diff hWQ x n)
          (by simpa [ψ, keyVec_def] using hM_norm hWK hembed_θ x i) (norm_nonneg _)
          (by positivity))) ((abs_real_inner_le_norm _ _).trans (mul_le_mul
        (by simpa [ψ₀, θ₀, queryVec_def] using
          hM_norm hWQ (fun x i ↦ (hembed_θ₀ x i).trans (by linarith)) x n)
        (by simpa [ψ, ψ₀, keyVec_def] using hM_diff hWK x i) (norm_nonneg _)
        (by positivity))))).trans_eq (by ring)
    exact (mul_le_mul h2 (inv_sqrt_nat_abs_le_one d) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hw_diff (x : Fin N → Fin 2) (n i : Fin N) (hi : i ∈ Finset.Iic n) :
      |attWeight ψ x n i - attWeight ψ₀ x n i| ≤ 8 * R ^ 2 * (R + 1) * ‖Δ.a‖ := by
    simp only [attWeight_def, Finset.mem_Iic.mp hi, ↓reduceIte]
    linarith [abs_softmax_sub_le (s := Finset.Iic n) (M := 2 * R ^ 2 * (R + 1) * ‖Δ.a‖)
      (by positivity) (fun j _ ↦ hscore_diff x n j) hi]
  let S (φ : UntiedWeights N d m r) (x : Fin N → Fin 2) (n : Fin N) :=
    ∑ i ∈ Finset.Iic n, attWeight φ x n i • valueVec φ x i
  have hS_diff (x n) : ‖S ψ x n - S ψ₀ x n‖ ≤ C_sum * ‖Δ.a‖ := by
    dsimp [S]; rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i ↦ 8 * R ^ 3 * (R + 1) ^ 2 *
        ‖Δ.a‖ + attWeight ψ₀ x n i * (R * ‖Δ.a‖)) fun i hi ↦ ?_).trans ?_)
    · rw [show attWeight ψ x n i • valueVec ψ x i - attWeight ψ₀ x n i • valueVec ψ₀ x i =
          (attWeight ψ x n i - attWeight ψ₀ x n i) • valueVec ψ x i + attWeight ψ₀ x n i •
          (valueVec ψ x i - valueVec ψ₀ x i) by rw [sub_smul, smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (attWeight_nonneg _ _ _ _)]
      exact (add_le_add (mul_le_mul (hw_diff x n i hi)
          (by simpa [ψ, valueVec_def] using hM_norm hWV hembed_θ x i)
          (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (by simpa [ψ, ψ₀, valueVec_def] using hM_diff hWV x i)
          (attWeight_nonneg _ _ _ _))).trans_eq (by ring)
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
        sum_attWeight_Iic]
      exact (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_univ
        (Finset.Iic n)).trans_eq (Fintype.card_fin N))) (by positivity)) le_rfl).trans_eq
        (by dsimp [C_sum]; ring)
  refine ⟨fun x n ↦ ?_, fun x n ↦ ?_⟩
  · have hattn_sub : ‖attnOut ψ x n - attnOut ψ₀ x n - bitVal (x n) • Δ.a‖ ≤
        C_sum * ‖Δ‖ * ‖Δ.a‖ := by
      rw [show attnOut ψ x n - attnOut ψ₀ x n - bitVal (x n) • Δ.a =
          Δ.W_O.toEuclideanLin (S ψ x n - S ψ₀ x n) by
        rw [← hembed_sub x n]; dsimp [S, ψ, ψ₀, θ₀]
        simp only [attnOut_def, TiedWeights.toUntied_W_O, hWO_eq, map_sub]; abel]
      exact (Δ.norm_W_O_toEuclideanLin_le _).trans
        ((mul_le_mul_of_nonneg_left (hS_diff x n) (norm_nonneg _)).trans_eq (by ring))
    have hattn_diff : ‖attnOut ψ x n - attnOut ψ₀ x n‖ ≤ (1 + C_sum) * ‖Δ.a‖ := by
      rw [← sub_add_cancel (attnOut ψ x n - attnOut ψ₀ x n) (bitVal (x n) • Δ.a)]
      linarith [(norm_add_le _ (bitVal (x n) • Δ.a)).trans (add_le_add hattn_sub
        (hbit (x n) Δ.a)), show C_sum * ‖Δ‖ * ‖Δ.a‖ ≤ C_sum * 1 * ‖Δ.a‖ by gcongr]
    rw [show tiedFfOut θ x n - tiedFfOut θ₀ x n - bitVal (x n) • Δ.a =
        (attnOut ψ x n - attnOut ψ₀ x n - bitVal (x n) • Δ.a) + Δ.W_2.toEuclideanLin
        (reluVec (θ.W_1.toEuclideanLin (attnOut ψ x n)) -
          reluVec (θ.W_1.toEuclideanLin (attnOut ψ₀ x n))) by
      dsimp [ψ, ψ₀, θ₀]; simp only [tiedFfOut_eq, ffOut_def, TiedWeights.toUntied_W_2,
        TiedWeights.toUntied_W_1, hW2_eq, map_sub]; abel]
    have hrel : ‖reluVec (θ.W_1.toEuclideanLin (attnOut ψ x n)) -
        reluVec (θ.W_1.toEuclideanLin (attnOut ψ₀ x n))‖ ≤ R * (1 + C_sum) * ‖Δ.a‖ := by
      refine (norm_reluVec_sub_le _ _).trans ?_; rw [← map_sub]
      exact (hW1 _).trans ((mul_le_mul_of_nonneg_left hattn_diff hR_pos.le).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add hattn_sub ((Δ.norm_W_2_toEuclideanLin_le _).trans
      (mul_le_mul_of_nonneg_left hrel (norm_nonneg _)))).trans_eq (by dsimp [C_ff]; ring))
  · have hS0 : ‖S ψ₀ x n‖ ≤ R ^ 2 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i ↦ attWeight ψ₀ x n i *
          (R * R)) fun i _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, sum_attWeight_Iic, one_mul, sq]))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (attWeight_nonneg _ _ _ _)]
      dsimp [ψ₀, θ₀]; rw [valueVec_def, TiedWeights.toUntied_W_V]
      exact mul_le_mul_of_nonneg_left ((hWV _).trans (mul_le_mul_of_nonneg_left
        (hembed_θ₀ x i) hR_pos.le)) (attWeight_nonneg _ _ _ _)
    have hattn0_sub : ‖attnOut ψ₀ x n - pVec n‖ ≤ (1 + R ^ 2) * ‖Δ‖ := by
      rw [show attnOut ψ₀ x n - pVec n = Δ.p n + Δ.W_O.toEuclideanLin (S ψ₀ x n) by
        dsimp [S, ψ₀, θ₀]; simp only [attnOut_def, embedVec_def, TiedWeights.toUntied_e,
          TiedWeights.toUntied_p, TiedWeights.toUntied_W_O, smul_zero, zero_add, hWO_eq,
          show θ.p n = pVec n + Δ.p n by simp [θ, θπ]]; abel]
      exact (norm_add_le (Δ.p n) _).trans ((add_le_add (Δ.norm_p_apply_le n)
        ((Δ.norm_W_O_toEuclideanLin_le _).trans (mul_le_mul_of_nonneg_left hS0
          (norm_nonneg _)))).trans_eq (by ring))
    have hattn0_norm : ‖attnOut ψ₀ x n‖ ≤ R + 1 + R ^ 2 := by
      have hp_le : ‖pVec n‖ ≤ R := (by simpa [θπ] using θπ.norm_p_apply_le n :
        ‖pVec n‖ ≤ ‖θπ‖).trans ((by dsimp [R₀]; linarith : ‖θπ‖ ≤ R₀).trans hR₀_le_R)
      rw [← sub_add_cancel (attnOut ψ₀ x n) (pVec n)]
      exact (norm_add_le _ _).trans (by nlinarith [show 0 ≤ 1 + R ^ 2 by positivity])
    rw [show tiedFfOut θ₀ x n - pVec n = (attnOut ψ₀ x n - pVec n) +
        Δ.W_2.toEuclideanLin (reluVec (θ.W_1.toEuclideanLin (attnOut ψ₀ x n))) by
      dsimp [ψ₀, θ₀]; simp only [tiedFfOut_eq, ffOut_def, TiedWeights.toUntied_W_2,
        TiedWeights.toUntied_W_1, hW2_eq]; abel]
    exact (norm_add_le _ _).trans ((add_le_add hattn0_sub ((Δ.norm_W_2_toEuclideanLin_le _).trans
      (mul_le_mul_of_nonneg_left ((norm_reluVec_le _).trans ((hW1 _).trans
        (mul_le_mul_of_nonneg_left hattn0_norm hR_pos.le))) (norm_nonneg _)))).trans_eq
      (by dsimp [C_β]; ring))

private lemma abs_add_cube_le (a b : ℝ) : |a + b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg (a + b)) (abs_add_le a b) 3
  nlinarith [sq_nonneg (|a| - |b|),
    mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (|a| - |b|))]

private lemma tiedLogit_localMinTied_expansion {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θπ := localMinTied p q pVec W_K W_Q W_V W_1
    let π₀ := stationaryDist p q 0; let π₁ := stationaryDist p q 1
    ∃ C_L C_E C_ff : ℝ, 0 < C_L ∧ 0 ≤ C_E ∧ 0 ≤ C_ff ∧
      ∀ (Δ : TiedWeights N d m r), ‖Δ‖ ≤ 1 →
        ∃ (L : Fin N → ℝ) (E : (Fin N → Fin 2) → Fin N → ℝ)
          (r_ff : (Fin N → Fin 2) → Fin N → EuclideanSpace ℝ (Fin d)),
          (∀ n, L n = Δ.b + ⟪pVec n, Δ.a⟫_ℝ) ∧ (∀ n, |L n| ≤ C_L * ‖Δ‖) ∧
          (∀ x n, tiedLogit (θπ + Δ) x n = θπ.b + (L n + E x n)) ∧
          (∀ x n, |E x n| ≤ C_E * ‖Δ‖ * ‖Δ.a‖) ∧
          (∀ x n, ‖r_ff x n‖ ≤ C_ff * ‖Δ‖ * ‖Δ.a‖) ∧
          (∀ n : Fin N,
            ∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
              (-(bitVal (x n.succ) - π₁) * (L n + E (initSeq x) n)) =
            π₀ * π₁ * (p + q - 1) * ‖Δ.a‖ ^ 2 - ∑ x : Fin (N + 1) → Fin 2,
              seqProb p q x * ((bitVal (x n.succ) - π₁) * ⟪Δ.a, r_ff (initSeq x) n⟫_ℝ)) := by
  intro θπ π₀ π₁; have hpq_ne : p + q ≠ 0 := ne_of_gt (add_pos hp₀ hq₀)
  obtain ⟨C_ff, C_β, hC_ff, _, hbounds⟩ :=
    tiedFfOut_perturbation_bounds (p := p) (q := q) pVec W_K W_Q W_V W_1
  let C_L := 1 + ‖θπ‖; let C_E := C_β + 1 + C_ff
  refine ⟨C_L, C_E, C_ff, by dsimp [C_L]; linarith [norm_nonneg θπ],
    by dsimp [C_E]; linarith, hC_ff, fun Δ hΔ ↦ ?_⟩
  let θ := θπ + Δ
  let θ₀ : TiedWeights N d m r := ⟨0, θ.p, θ.W_O, θ.W_K, θ.W_Q, θ.W_V, θ.W_2, θ.W_1, θ.b⟩
  obtain ⟨hff_bound, hff0_bound⟩ := hbounds Δ hΔ
  let z₀ (n) := tiedFfOut θ₀ (fun _ ↦ 0) n
  let r_ff (x n) := tiedFfOut θ x n - z₀ n - bitVal (x n) • Δ.a
  let L (n) := Δ.b + ⟪pVec n, Δ.a⟫_ℝ
  let E (x n) := ⟪Δ.a, z₀ n - pVec n⟫_ℝ + bitVal (x n) * ‖Δ.a‖ ^ 2 + ⟪Δ.a, r_ff x n⟫_ℝ
  have hr_norm (x n) : ‖r_ff x n‖ ≤ C_ff * ‖Δ‖ * ‖Δ.a‖ := by
    dsimp [r_ff, z₀]
    rw [← tiedFfOut_congr_of_a_zero (θ := θ₀) rfl x (fun _ ↦ 0) n]; exact hff_bound x n
  have hz (n) : ⟪Δ.a, z₀ n - pVec n⟫_ℝ = ⟪Δ.a, z₀ n⟫_ℝ - ⟪pVec n, Δ.a⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm Δ.a (pVec n)]
  refine ⟨L, E, r_ff, fun _ ↦ rfl, fun n ↦ ?_, fun x n ↦ ?_, fun x n ↦ ?_, hr_norm, fun n ↦ ?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add Δ.abs_b_le ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (θπ.norm_p_apply_le n) Δ.norm_a_le (norm_nonneg _)
        (norm_nonneg _)))).trans_eq (by dsimp [C_L]; ring))
  · have h1 : ⟪Δ.a, tiedFfOut θ x n⟫_ℝ =
        ⟪Δ.a, z₀ n⟫_ℝ + bitVal (x n) * ‖Δ.a‖ ^ 2 + ⟪Δ.a, r_ff x n⟫_ℝ := by
      rw [show tiedFfOut θ x n = z₀ n + bitVal (x n) • Δ.a + r_ff x n by dsimp [r_ff]; abel,
        inner_add_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [tiedLogit_eq, logit_def, TiedWeights.toUntied_a, TiedWeights.toUntied_b,
      show θ.a = Δ.a by simp [θ, θπ], show θ.b = θπ.b + Δ.b by simp [θ, θπ], ← tiedFfOut_eq, h1]
    dsimp [L, E]; rw [hz n]; ring
  · have hbit : |bitVal (x n) * ‖Δ.a‖ ^ 2| ≤ ‖Δ‖ * ‖Δ.a‖ := by
      rw [abs_of_nonneg (mul_nonneg (bitVal_nonneg _) (sq_nonneg _)), sq]
      exact (mul_le_mul (bitVal_le_one _) (mul_le_mul_of_nonneg_right Δ.norm_a_le (norm_nonneg _))
        (by positivity) zero_le_one).trans_eq (one_mul _)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_real_inner_le_norm _ _) hbit)) (abs_real_inner_le_norm _ _))).trans
      ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hff0_bound (fun _ ↦ 0) n)
        (norm_nonneg _)) le_rfl) (mul_le_mul_of_nonneg_left ((hr_norm x n).trans
        (mul_le_mul_of_nonneg_left (Δ.norm_a_le.trans hΔ) (by positivity)))
        (norm_nonneg _))).trans_eq (by dsimp [C_E]; ring))
  · simp_rw [show ∀ x : Fin (N + 1) → Fin 2, seqProb p q x * (-(bitVal (x n.succ) - π₁) *
        (L n + E (initSeq x) n)) = -(Δ.b + ⟪Δ.a, z₀ n⟫_ℝ) * (seqProb p q x *
        (bitVal (x n.succ) - π₁)) - ‖Δ.a‖ ^ 2 * (seqProb p q x * ((bitVal (x n.succ) - π₁) *
        bitVal (x n.castSucc))) - seqProb p q x * ((bitVal (x n.succ) - π₁) *
        ⟪Δ.a, r_ff (initSeq x) n⟫_ℝ) from fun x ↦ by
        dsimp [L, E]; rw [initSeq_apply, hz n]; ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [π₀, π₁]; rw [expect_next_sub_stationary_eq_zero hpq_ne n,
      expect_next_sub_stationary_mul_curr hpq_ne n]; ring

private lemma bce_taylor_quad_lower {y b₀ L E π₀ π₁ C_L C_E A_L normΔ normA : ℝ}
    (hπ₀₁ : 0 ≤ π₀ * π₁) (hsig : Real.sigmoid b₀ = π₁)
    (hsig_prod : Real.sigmoid b₀ * (1 - Real.sigmoid b₀) = π₀ * π₁)
    (hL : |L| ≤ C_L * normΔ) (hE : |E| ≤ C_E * normΔ * normA) (hCE : 0 ≤ C_E)
    (hA_L : A_L = (2 / 3 : ℝ) * C_L) (hΔ : 0 ≤ normΔ) (hΔ1 : normΔ ≤ 1)
    (_ha : 0 ≤ normA) (ha1 : normA ≤ 1) :
    -(y - π₁) * (L + E) + ((4⁻¹ * (π₀ * π₁) - A_L * normΔ) * L ^ 2 -
      (2⁻¹ * (π₀ * π₁) * C_E ^ 2 * normΔ ^ 2 + (2 / 3 : ℝ) * C_E ^ 3 * normΔ) * normA ^ 2) ≤
      binaryCrossEntropyLogit y (b₀ + (L + E)) - binaryCrossEntropyLogit y b₀ := by
  have htay := (abs_le.mp (abs_binaryCrossEntropyLogit_taylor y b₀ (L + E))).1
  rw [hsig_prod, hsig] at htay
  have hsos : (1 / 2 : ℝ) * L ^ 2 - E ^ 2 ≤ (L + E) ^ 2 := by nlinarith [sq_nonneg (L + 2 * E)]
  have hE_sq : E ^ 2 ≤ C_E ^ 2 * normΔ ^ 2 * normA ^ 2 := by
    rw [← sq_abs E]; exact (pow_le_pow_left₀ (abs_nonneg _) hE 2).trans_eq (by ring)
  have hL_cube : (2 / 3 : ℝ) * |L| ^ 3 ≤ A_L * normΔ * L ^ 2 := by
    rw [show (2 / 3 : ℝ) * |L| ^ 3 = (2 / 3 : ℝ) * |L| * |L| ^ 2 by ring,
      show A_L * normΔ * L ^ 2 = (2 / 3 : ℝ) * (C_L * normΔ) * L ^ 2 by rw [hA_L]; ring, sq_abs]
    gcongr
  have hE_cube : (2 / 3 : ℝ) * |E| ^ 3 ≤ (2 / 3 : ℝ) * C_E ^ 3 * normΔ * normA ^ 2 := by
    have hΔ3 : normΔ ^ 3 * normA ^ 3 ≤ normΔ * normA ^ 2 := by
      have : normΔ ^ 2 * normA ≤ 1 := by nlinarith [sq_nonneg (normΔ - 1)]
      nlinarith [mul_nonneg hΔ (sq_nonneg normA)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hE 3)
      (by positivity)).trans ((mul_le_mul_of_nonneg_left hΔ3
        (by positivity : 0 ≤ (2 / 3 : ℝ) * C_E ^ 3)).trans_eq (by ring) |>.trans_eq' (by ring))
  linarith only [htay, mul_le_mul_of_nonneg_left hsos (by positivity : 0 ≤ 2⁻¹ * (π₀ * π₁)),
    mul_le_mul_of_nonneg_left hE_sq (by positivity : 0 ≤ 2⁻¹ * (π₀ * π₁)),
    abs_add_cube_le L E, hL_cube, hE_cube]

/-- Uniform second-order Taylor lower bound around $\boldsymbol{\theta}_\pi$ when $p + q > 1$:
there exist $\delta_0 > 0$ and $c > 0$ such that for all perturbations $\Delta$ with
$\|\Delta\| \le \delta_0$,
$L(\boldsymbol{\theta}_\pi + \Delta) - L(\boldsymbol{\theta}_\pi) \ge c (\Delta_b^2 +
\|\Delta_{\mathbf{a}}\|^2)$. This requires neither directional ray decrease nor
differentiability of ReLU away from $\boldsymbol{\theta}_\pi$. -/
theorem tiedLoss_localMinTied_coercive_lowerBound {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θπ := localMinTied p q pVec W_K W_Q W_V W_1
    ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ Δ : TiedWeights N d m r, ‖Δ‖ ≤ δ₀ →
      c * (Δ.b ^ 2 + ‖Δ.a‖ ^ 2) ≤ tiedLoss p q (θπ + Δ) - tiedLoss p q θπ := by
  intro θπ; have hpq_ne : p + q ≠ 0 := ne_of_gt (add_pos hp₀ hq₀)
  have hN_pos : (0 : ℝ) < 1 / N := by positivity
  obtain ⟨lam, _, hcoerc⟩ := hessianAlpha_coercive hp₀ hq₀ hpq hN pVec
  obtain ⟨C_L, C_E, C_ff, _, hCE, _, hexp⟩ :=
    tiedLogit_localMinTied_expansion hp₀ hq₀ pVec W_K W_Q W_V W_1
  let π₀ := stationaryDist p q 0; let π₁ := stationaryDist p q 1
  have hπ₀₁ := mul_pos (stationaryDist_pos hp₀ hq₀ 0) (stationaryDist_pos hp₀ hq₀ 1)
  let A_L := (2 / 3 : ℝ) * C_L
  let A_a := C_ff + 2⁻¹ * (π₀ * π₁) * C_E ^ 2 + (2 / 3 : ℝ) * C_E ^ 3
  have hA_L : 0 < A_L := by dsimp [A_L]; positivity
  let δ₀ := min 1 (min ((8⁻¹ * (π₀ * π₁)) / A_L)
    (((3 / 4 : ℝ) * (π₀ * π₁) * (p + q - 1)) / (A_a + 1)))
  refine ⟨δ₀, 8⁻¹ * lam, lt_min zero_lt_one (lt_min (div_pos (by positivity) hA_L)
    (div_pos (by positivity) (by dsimp [A_a]; positivity))), by positivity, fun Δ hΔ_le ↦ ?_⟩
  have hΔ1 : ‖Δ‖ ≤ 1 := hΔ_le.trans (min_le_left _ _)
  have hΔ_AL : A_L * ‖Δ‖ ≤ 8⁻¹ * (π₀ * π₁) := (mul_le_mul_of_nonneg_left
    (hΔ_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hA_L.le).trans_eq
    (mul_div_cancel₀ _ hA_L.ne')
  have hΔ_Aa : A_a * ‖Δ‖ ≤ (3 / 4 : ℝ) * (π₀ * π₁) * (p + q - 1) :=
    ((mul_le_mul_of_nonneg_right (by linarith : A_a ≤ A_a + 1) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hΔ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (by positivity))).trans_eq (mul_div_cancel₀ _ (by dsimp [A_a]; positivity))
  obtain ⟨L, E, r_ff, hL_eq, hL_bound, hδ_decomp, hE_bound, hr_ff_norm, hlin_split⟩ := hexp Δ hΔ1
  have hsig : Real.sigmoid θπ.b = π₁ := by
    simp [θπ, π₁, stationaryDist_one, sigmoid_log_div hp₀ hq₀]
  have hsig_prod : Real.sigmoid θπ.b * (1 - Real.sigmoid θπ.b) = π₀ * π₁ := by
    rw [hsig, stationaryDist_one_sub_one hpq_ne]; ring
  have hsum_prob : ∑ x : Fin (N + 1) → Fin 2, seqProb p q x = 1 := sum_seqProb_eq_one hpq_ne
  have hloss_sub : tiedLoss p q (θπ + Δ) - tiedLoss p q θπ = (1 / (N : ℝ)) * ∑ n : Fin N,
      ∑ x : Fin (N + 1) → Fin 2, seqProb p q x * (binaryCrossEntropyLogit (bitVal (x n.succ))
        (tiedLogit (θπ + Δ) (initSeq x) n) -
        binaryCrossEntropyLogit (bitVal (x n.succ)) θπ.b) := by
    rw [tiedLoss_eq_binaryCrossEntropyLogit, tiedLoss_eq_binaryCrossEntropyLogit]
    simp only [← mul_sub, ← Finset.sum_sub_distrib, show ∀ x n, tiedLogit θπ x n = θπ.b from
      fun x n ↦ tiedLogit_of_a_zero (localMinTied_a p q pVec W_K W_Q W_V W_1) x n]
  have hterm_lower (n : Fin N) :
      (8⁻¹ * (π₀ * π₁) - A_L * ‖Δ‖) * L n ^ 2 +
        8⁻¹ * (π₀ * π₁) * (L n ^ 2 + 2 * (p + q - 1) * ‖Δ.a‖ ^ 2) +
        ((3 / 4 : ℝ) * (π₀ * π₁) * (p + q - 1) - A_a * ‖Δ‖) * ‖Δ.a‖ ^ 2 ≤
      ∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
        (binaryCrossEntropyLogit (bitVal (x n.succ)) (tiedLogit (θπ + Δ) (initSeq x) n) -
          binaryCrossEntropyLogit (bitVal (x n.succ)) θπ.b) := by
    have hrff_sum : |∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
        ((bitVal (x n.succ) - π₁) * ⟪Δ.a, r_ff (initSeq x) n⟫_ℝ)| ≤ C_ff * ‖Δ‖ * ‖Δ.a‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hsum_prob, one_mul]))
      have hdiff1 : |bitVal (x n.succ) - π₁| ≤ 1 := abs_le.mpr ⟨by
        linarith [bitVal_nonneg (x n.succ), stationaryDist_lt_one hp₀ hq₀ 1],
        by linarith [bitVal_le_one (x n.succ), stationaryDist_pos hp₀ hq₀ 1]⟩
      rw [abs_mul, abs_of_nonneg (seqProb_pos hp₀ hp₁ hq₀ hq₁ x).le, abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hdiff1 ((abs_real_inner_le_norm Δ.a _).trans
        (mul_le_mul_of_nonneg_left (hr_ff_norm _ _) (norm_nonneg _))) (abs_nonneg _)
        zero_le_one) (seqProb_pos hp₀ hp₁ hq₀ hq₁ x).le).trans_eq (by ring)
    let R_a := 2⁻¹ * (π₀ * π₁) * C_E ^ 2 * ‖Δ‖ ^ 2 + (2 / 3 : ℝ) * C_E ^ 3 * ‖Δ‖
    refine le_trans ?_ (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      ((hδ_decomp (initSeq x) n).symm ▸ bce_taylor_quad_lower (hπ₀₁.le : 0 ≤ π₀ * π₁) hsig
        hsig_prod (hL_bound n) (hE_bound (initSeq x) n) hCE (rfl : A_L = (2 / 3 : ℝ) * C_L)
        (norm_nonneg _) hΔ1 (norm_nonneg _) (Δ.norm_a_le.trans hΔ1))
      (seqProb_pos hp₀ hp₁ hq₀ hq₁ x).le)
    conv_rhs => arg 2; ext x; rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_prob, one_mul, hlin_split n]
    have hAa : (C_ff * ‖Δ‖ + R_a) * ‖Δ.a‖ ^ 2 ≤ A_a * ‖Δ‖ * ‖Δ.a‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp [A_a, R_a]; linarith [mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg Δ] :
        ‖Δ‖ ^ 2 ≤ ‖Δ‖) (by positivity : 0 ≤ 2⁻¹ * (π₀ * π₁) * C_E ^ 2)]
    dsimp only [π₀, π₁, R_a] at hrff_sum hAa ⊢; linarith only [(abs_le.mp hrff_sum).2, hAa]
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ hterm_lower n) hN_pos.le
  rw [← hloss_sub] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, mul_add] at hsum
  simp_rw [← mul_assoc, show ∀ c : ℝ, (1 / (N : ℝ)) * (N : ℝ) * c = c from fun _ ↦ by
    field_simp [Nat.cast_ne_zero.mpr hN.ne']] at hsum
  have hmid : 8⁻¹ * lam * (Δ.b ^ 2 + ‖Δ.a‖ ^ 2) ≤
      8⁻¹ * (π₀ * π₁ * ((1 / (N : ℝ)) * ∑ n : Fin N, L n ^ 2 + 2 * (p + q - 1) * ‖Δ.a‖ ^ 2)) :=
    ((mul_le_mul_of_nonneg_left (hcoerc Δ.b Δ.a) (by norm_num : (0 : ℝ) ≤ 8⁻¹)).trans_eq'
      (by ring)).trans_eq (by
      have hquad := hessianAlpha_quadForm p q hN pVec Δ.b Δ.a
      dsimp only at hquad; dsimp only [π₀, π₁]; simp_rw [hL_eq]; rw [hquad])
  linarith only [hsum, hmid, mul_nonneg (sub_nonneg.mpr hΔ_AL)
    (mul_nonneg hN_pos.le (Finset.sum_nonneg (s := Finset.univ) fun n _ ↦ sq_nonneg (L n))),
    mul_nonneg (sub_nonneg.mpr hΔ_Aa) (sq_nonneg ‖Δ.a‖)]

/-- Theorem 2(i) (`thm:localmin_tie`): for $(p, q) \in (0, 1)^2$ with $p + q > 1$ and $N > 0$,
$\boldsymbol{\theta}_\pi$ is a local minimum of `tiedLoss p q` (`IsLocalMin`), strictly
suboptimal relative to `entropyRate p q`. -/
theorem isLocalMin_localMinTied {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    IsLocalMin (tiedLoss p q) (localMinTied p q pVec W_K W_Q W_V W_1) ∧
      entropyRate p q < tiedLoss p q (localMinTied p q pVec W_K W_Q W_V W_1) := by
  let θπ := localMinTied p q pVec W_K W_Q W_V W_1
  obtain ⟨δ₀, c, hδ₀, hc, hbound⟩ :=
    tiedLoss_localMinTied_coercive_lowerBound hp₀ hp₁ hq₀ hq₁ hpq hN pVec W_K W_Q W_V W_1
  refine ⟨?_, entropyRate_lt_tiedLoss_localMinTied hp₀ hp₁ hq₀ hq₁ hpq hN pVec W_K W_Q W_V W_1⟩
  refine Metric.eventually_nhds_iff.mpr ⟨δ₀, hδ₀, fun θ hθ ↦ ?_⟩
  have hdist : ‖θ - θπ‖ ≤ δ₀ := by rw [← dist_eq_norm]; exact le_of_lt hθ
  rw [show θ = θπ + (θ - θπ) by abel]
  linarith [hbound (θ - θπ) hdist,
    mul_nonneg hc.le (add_nonneg (sq_nonneg (θ - θπ).b) (sq_nonneg ‖(θ - θπ).a‖))]

private lemma hasDerivAt_kink_branch (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 8 : ℝ) * binaryCrossEntropyLogit 0 (c * s) +
      (3 / 8 : ℝ) * binaryCrossEntropyLogit 1 (c * s)) (-(1 / 8 : ℝ) * c) 0 := by
  have hb (y : ℝ) :
      HasDerivAt (fun s ↦ binaryCrossEntropyLogit y (c * s)) (-(y - 2⁻¹) * c) 0 := by
    simpa [Function.comp_def, mul_zero, Real.sigmoid_zero] using
      (hasDerivAt_binaryCrossEntropyLogit y (c * 0)).comp 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c)
  convert ((hb 0).const_mul (1 / 8 : ℝ)).add ((hb 1).const_mul (3 / 8 : ℝ)) using 1; ring

private lemma not_differentiableAt_kink_ray_1d {t : ℝ} (ht : 0 < t) :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦
      (1 / 8 : ℝ) * binaryCrossEntropyLogit 0 (t * s + t ^ 2 * relu s) +
      (3 / 8 : ℝ) * binaryCrossEntropyLogit 1 (t * s + t ^ 2 * relu s) +
      (3 / 8 : ℝ) * binaryCrossEntropyLogit 0 ((t + t ^ 2) * (t + s)) +
      (1 / 8 : ℝ) * binaryCrossEntropyLogit 1 ((t + t ^ 2) * (t + s))) 0 := by
  intro hdiff
  have hlin : Differentiable ℝ (fun s : ℝ ↦ (t + t ^ 2) * (t + s)) :=
    (differentiable_const _).mul ((differentiable_const t).add differentiable_id)
  have hg_sm := ((((differentiable_binaryCrossEntropyLogit 0).comp hlin).const_mul (3 / 8)).add
    (((differentiable_binaryCrossEntropyLogit 1).comp hlin).const_mul (1 / 8))) 0
  let f : ℝ → ℝ := fun s ↦ (1 / 8 : ℝ) * binaryCrossEntropyLogit 0 (t * s + t ^ 2 * relu s) +
    (3 / 8 : ℝ) * binaryCrossEntropyLogit 1 (t * s + t ^ 2 * relu s)
  have hd_at : HasDerivAt f (deriv f 0) 0 :=
    (by convert hdiff.sub hg_sm using 1; ext s; simp [f] : DifferentiableAt ℝ f 0).hasDerivAt
  have hev_p : f =ᶠ[𝓝[Set.Ici 0] 0] fun s : ℝ ↦ (1 / 8 : ℝ) * binaryCrossEntropyLogit 0
      ((t + t ^ 2) * s) + (3 / 8 : ℝ) * binaryCrossEntropyLogit 1 ((t + t ^ 2) * s) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 ≤ s) ↦ by
      simp [f, show t * s + t ^ 2 * relu s = (t + t ^ 2) * s by rw [relu_of_nonneg hs]; ring]
  have hev_n : f =ᶠ[𝓝[Set.Iic 0] 0] fun s : ℝ ↦ (1 / 8 : ℝ) *
      binaryCrossEntropyLogit 0 (t * s) + (3 / 8 : ℝ) * binaryCrossEntropyLogit 1 (t * s) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≤ 0) ↦ by
      simp [f, show t * s + t ^ 2 * relu s = t * s by rw [relu_of_nonpos hs, mul_zero, add_zero]]
  have h1 := (uniqueDiffWithinAt_Ici 0).eq_deriv (Set.Ici 0)
    ((hd_at.hasDerivWithinAt (s := Set.Ici 0)).congr_of_eventuallyEq hev_p.symm (by simp [f]))
    (hasDerivAt_kink_branch (t + t ^ 2)).hasDerivWithinAt
  have h2 := (uniqueDiffWithinAt_Iic 0).eq_deriv (Set.Iic 0)
    ((hd_at.hasDerivWithinAt (s := Set.Iic 0)).congr_of_eventuallyEq hev_n.symm (by simp [f]))
    (hasDerivAt_kink_branch t).hasDerivWithinAt
  nlinarith [sq_pos_of_pos ht]

/-- Counterexample showing an erratum in `proofs.tex:353-366`: even at a valid
$\boldsymbol{\theta}_\pi$ with $p + q > 1$, there exists a unit direction $\mathbf{u}$
(`‖u‖ = 1`) along which $\nabla L(\boldsymbol{\theta}_\pi + \varepsilon \mathbf{u})$ fails to
exist for **every** $\varepsilon > 0$ because a ReLU unit sits on a kink
$(\mathbf{W}_1 \mathbf{y}_n)_j = 0$. -/
theorem not_differentiableAt_tiedLoss_along_unit_ray :
    let pVec : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let M1 : Matrix (Fin 1) (Fin 1) ℝ := onesMat 1 1
    let θπ := localMinTied (3 / 4) (3 / 4) pVec 0 0 0 M1
    ∃ u : TiedWeights 1 1 1 1, ‖u‖ = 1 ∧
      ∀ ε : ℝ, 0 < ε → ¬ DifferentiableAt ℝ (tiedLoss (3 / 4) (3 / 4)) (θπ + ε • u) := by
  intro pVec M1 θπ; let v1 : EuclideanSpace ℝ (Fin 1) := onesVec 1
  let δ : TiedWeights 1 1 1 1 := ⟨v1, fun _ ↦ 0, 0, 0, 0, 0, M1, 0, 0⟩
  have hδ_pos : 0 < ‖δ‖ := lt_of_lt_of_le zero_lt_one (δ.norm_a_le.trans' (by
    nlinarith [norm_nonneg δ.a, show ‖δ.a‖ ^ 2 = 1 by simp [δ, v1]]))
  refine ⟨‖δ‖⁻¹ • δ, by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ_pos.le),
    inv_mul_cancel₀ hδ_pos.ne'], fun ε hε ⟨f', hf'⟩ ↦ ?_⟩
  let t := ε / ‖δ‖; have ht : 0 < t := div_pos hε hδ_pos
  rw [show θπ + ε • (‖δ‖⁻¹ • δ) = θπ + t • δ by dsimp [t]; rw [smul_smul, div_eq_mul_inv]] at hf'
  let η : TiedWeights 1 1 1 1 := ⟨0, fun _ ↦ v1, 0, 0, 0, 0, 0, 0, 0⟩
  have hline :
      DifferentiableAt ℝ (fun s : ℝ ↦ tiedLoss (3 / 4) (3 / 4) ((θπ + t • δ) + s • η)) 0 :=
    ((show HasFDerivAt (tiedLoss (3 / 4) (3 / 4)) f' ((θπ + t • δ) + (0 : ℝ) • η) by
      simpa only [zero_smul, add_zero] using hf').comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add (θπ + t • δ))).differentiableAt
  have hev : (fun s : ℝ ↦ tiedLoss (3 / 4) (3 / 4) ((θπ + t • δ) + s • η)) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ (1 / 8 : ℝ) * binaryCrossEntropyLogit 0 (t * s + t ^ 2 * relu s) +
        (3 / 8 : ℝ) * binaryCrossEntropyLogit 1 (t * s + t ^ 2 * relu s) +
        (3 / 8 : ℝ) * binaryCrossEntropyLogit 0 ((t + t ^ 2) * (t + s)) +
        (1 / 8 : ℝ) * binaryCrossEntropyLogit 1 ((t + t ^ 2) * (t + s))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos ht)] with s hs
    have hts : 0 ≤ t + s := by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hs)).1]
    let φ := (θπ + t • δ) + s • η
    have ⟨ha_eq, hW1, hW2, hWO, hb⟩ : φ.a = t • v1 ∧ φ.W_1 = M1 ∧ φ.W_2 = t • M1 ∧
        φ.W_O = 0 ∧ φ.b = 0 := by simp [φ, θπ, δ, η]
    have hemb (x : Fin 1 → Fin 2) : embedVec φ.toUntied x 0 = (bitVal (x 0) * t + s) • v1 := by
      rw [embedVec_def, show φ.toUntied.p 0 = s • v1 by ext j; simp [φ, θπ, pVec, δ, η, v1],
        show φ.toUntied.e = t • v1 by simp [ha_eq], smul_smul, ← add_smul]
    have hM2 (c : ℝ) : (t • M1).toEuclideanLin (reluVec (M1.toEuclideanLin (c • v1))) =
        (t * relu c) • v1 := by ext i; simp [M1, v1, reluVec_apply]
    have hlogit (x : Fin 1 → Fin 2) : tiedLogit φ x 0 =
        t * (bitVal (x 0) * t + s) + t ^ 2 * relu (bitVal (x 0) * t + s) := by
      simp only [tiedLogit_eq, logit_def, TiedWeights.toUntied_a, TiedWeights.toUntied_b, ha_eq,
        hb, add_zero, ffOut_def, attnOut_of_W_O_zero (θ := φ.toUntied) (by simp [hWO]),
        TiedWeights.toUntied_W_2, TiedWeights.toUntied_W_1, hW1, hW2, hM2, hemb,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        show ⟪v1, v1⟫_ℝ = 1 by simp [v1]]; ring
    change tiedLoss (3 / 4) (3 / 4) φ = _; rw [tiedLoss_eq_binaryCrossEntropyLogit]
    simp only [Nat.cast_one, div_one, one_mul, Fin.sum_univ_one, hlogit]
    let hequiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 := ⟨fun x ↦ (x 0, x 1), fun p ↦ ![p.1, p.2],
      fun x ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← hequiv.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, seqProb_def, Fin.prod_univ_one, initSeq_apply,
      hequiv, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, stationaryDist_zero, stationaryDist_one]
    norm_num; rw [relu_of_nonneg hts]; ring_nf
  exact not_differentiableAt_kink_ray_1d ht (hline.congr_of_eventuallyEq hev.symm)

/-! ### 5. Theorem 3 (`thm:localmin_notie`): Untied Hessian Indefiniteness and Saddle Point -/

/-- Lower-right $2d \times 2d$ block $\mathbf{C}$ of the untied Hessian with respect to
$(\mathbf{a}, \mathbf{e})$ (`proofs.tex:405`). -/
noncomputable def untiedHessianLowerRight (p q : ℝ) {N d : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (posSecondMomentMatrix pVec) ((p + q - 1) • (1 : Matrix (Fin d) (Fin d) ℝ))
    ((p + q - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0

/-- Reduced $(1 + d + d) \times (1 + d + d)$ untied Hessian
$\mathbf{H}_\alpha^{\mathrm{untied}}$ with respect to $(b, \mathbf{a}, \mathbf{e})$ at
$\bar{\boldsymbol{\theta}}_\pi$ (`proofs.tex:389-394`). -/
noncomputable def untiedHessianAlpha (p q : ℝ) {N d : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Unit ⊕ (Fin d ⊕ Fin d)) (Unit ⊕ (Fin d ⊕ Fin d)) ℝ :=
  (stationaryDist p q 0 * stationaryDist p q 1) •
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
      (Matrix.replicateRow Unit (Sum.elim (meanPosVec pVec) 0))
      (Matrix.replicateCol Unit (Sum.elim (meanPosVec pVec) 0))
      (untiedHessianLowerRight p q pVec)

/-- Schur complement $\mathbf{M} = \mathbf{C} - \mathbf{b}\mathbf{b}^\top$ of the untied
Hessian (`proofs.tex:412-426`). -/
noncomputable def untiedSchurComplement (p q : ℝ) {N d : ℕ}
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (posCovMatrix pVec) ((p + q - 1) • (1 : Matrix (Fin d) (Fin d) ℝ))
    ((p + q - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0

/-- Full block-diagonal Hessian $\mathbf{H}(\bar{\boldsymbol{\theta}}_\pi) =
\mathrm{diag}(\mathbf{H}_\alpha^{\mathrm{untied}}, 0)$ (`proofs.tex:386`). -/
noncomputable def fullHessianUntied (p q : ℝ) (N d m r : ℕ)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix ((Unit ⊕ (Fin d ⊕ Fin d)) ⊕ BackboneWeights.Idx N d m r)
      ((Unit ⊕ (Fin d ⊕ Fin d)) ⊕ BackboneWeights.Idx N d m r) ℝ :=
  Matrix.fromBlocks (untiedHessianAlpha p q pVec) 0 0 0

/-- Schur-complement identity `C - b bᵀ = M` for the untied Hessian (`proofs.tex:412-426`). -/
theorem untiedHessianLowerRight_sub_vecMulVec_eq (p q : ℝ) {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    untiedHessianLowerRight p q pVec -
      Matrix.vecMulVec (Sum.elim (meanPosVec pVec) 0) (Sum.elim (meanPosVec pVec) 0) =
      untiedSchurComplement p q pVec := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [untiedHessianLowerRight, untiedSchurComplement, Matrix.vecMulVec_apply,
      ← posSecondMomentMatrix_sub_vecMulVec_eq hN pVec]

/-- Exact quadratic form of $\mathbf{H}_\alpha^{\mathrm{untied}}$ on $(v_b, \mathbf{v}_a,
\mathbf{v}_e) \in \mathbb{R}^{1 + d + d}$. -/
theorem untiedHessianAlpha_quadForm (p q : ℝ) {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) (vb : ℝ) (va ve : EuclideanSpace ℝ (Fin d)) :
    let v : Unit ⊕ (Fin d ⊕ Fin d) → ℝ :=
      Sum.elim (fun _ ↦ vb) (Sum.elim (fun j ↦ va j) (fun j ↦ ve j))
    v ⬝ᵥ (untiedHessianAlpha p q pVec *ᵥ v) =
      stationaryDist p q 0 * stationaryDist p q 1 *
        ((1 / (N : ℝ)) * ∑ n : Fin N, (vb + ⟪pVec n, va⟫_ℝ) ^ 2 +
          2 * (p + q - 1) * ⟪va, ve⟫_ℝ) := by
  intro v; let w : Fin d ⊕ Fin d → ℝ := Sum.elim (fun j ↦ va j) (fun j ↦ ve j)
  rw [untiedHessianAlpha, fromBlocks_unit_quad]
  have hdot_uw : Sum.elim (meanPosVec pVec : Fin d → ℝ) 0 ⬝ᵥ w = ⟪meanPosVec pVec, va⟫_ℝ := by
    simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hbot : w ⬝ᵥ (untiedHessianLowerRight p q pVec *ᵥ w) =
      (1 / (N : ℝ)) * ∑ n : Fin N, ⟪pVec n, va⟫_ℝ ^ 2 + 2 * (p + q - 1) * ⟪va, ve⟫_ℝ := by
    rw [untiedHessianLowerRight, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [w, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_posSecondMomentMatrix, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm (fun j : Fin d ↦ ve j) (fun j ↦ va j)]; ring
  rw [hdot_uw, hbot, avg_sq_add_inner hN pVec vb va]; ring

/-- When $d > 0$, `untiedSchurComplement` fails to be positive definite because the
bottom-right $\mathbf{e}$-block is zero (`proofs.tex:427-431`). -/
theorem untiedSchurComplement_not_posDef (p q : ℝ) {N d : ℕ} (hd : 0 < d)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) : ¬ (untiedSchurComplement p q pVec).PosDef := by
  intro hpd; let v : Fin d ⊕ Fin d → ℝ := Sum.elim 0 (Pi.single ⟨0, hd⟩ 1)
  have hpos := hpd.dotProduct_mulVec_pos (x := v) fun h ↦ by
    simpa [v] using congr_fun h (.inr ⟨0, hd⟩)
  have hzero : star v ⬝ᵥ (untiedSchurComplement p q pVec *ᵥ v) = 0 := by
    simp [v, untiedSchurComplement]
  linarith

private lemma untied_fromBlocks_schur (p q : ℝ) {N d : ℕ} (hN : 0 < N)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    let B : Matrix Unit (Fin d ⊕ Fin d) ℝ :=
      Matrix.replicateRow Unit (Sum.elim (meanPosVec pVec) 0)
    (untiedHessianAlpha p q pVec = (stationaryDist p q 0 * stationaryDist p q 1) •
      Matrix.fromBlocks 1 B Bᴴ (untiedHessianLowerRight p q pVec)) ∧
    (let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
     untiedHessianLowerRight p q pVec - Bᴴ * (1 : Matrix Unit Unit ℝ)⁻¹ * B =
       untiedSchurComplement p q pVec) := by
  intro B
  have hB : Bᴴ = Matrix.replicateCol Unit (Sum.elim (meanPosVec pVec) 0) := by ext; rfl
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  refine ⟨by rw [untiedHessianAlpha, hB], ?_⟩
  rw [inv_one, Matrix.mul_one, hB, ← untiedHessianLowerRight_sub_vecMulVec_eq p q hN pVec]
  simp [B, Matrix.vecMulVec_eq Unit]

/-- Theorem 3 (`thm:localmin_notie`, `proofs.tex:410-431`): when $d > 0$, $N > 0$, and
$p, q > 0$, $\mathbf{H}_\alpha^{\mathrm{untied}}$ is not positive definite by Schur-complement
reduction to `untiedSchurComplement_not_posDef`. -/
theorem untiedHessianAlpha_not_posDef {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    ¬ (untiedHessianAlpha p q pVec).PosDef := by
  intro hpd; have hpi := mul_pos (stationaryDist_pos hp₀ hq₀ 0) (stationaryDist_pos hp₀ hq₀ 1)
  obtain ⟨heq, hschur⟩ := untied_fromBlocks_schur p q hN pVec
  let B : Matrix Unit (Fin d ⊕ Fin d) ℝ := Matrix.replicateRow Unit (Sum.elim (meanPosVec pVec) 0)
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  have hblock : (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B Bᴴ
      (untiedHessianLowerRight p q pVec)).PosDef := by
    rw [show Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B Bᴴ _ = (stationaryDist p q 0 *
      stationaryDist p q 1)⁻¹ • untiedHessianAlpha p q pVec by
      rw [heq, smul_smul, inv_mul_cancel₀ hpi.ne', one_smul]]; exact hpd.smul (inv_pos.mpr hpi)
  have hpsd := hschur ▸ (Matrix.PosDef.fromBlocks₁₁ B _ Matrix.PosDef.one).mp hblock.posSemidef
  exact untiedSchurComplement_not_posDef p q hd pVec (hpsd.posDef_iff_det_ne_zero.mpr (by
    rw [← hschur, inv_one, Matrix.mul_one, ← Matrix.det_fromBlocks_one₁₁]
    exact hblock.det_pos.ne'))

/-- Indefiniteness of $\mathbf{H}_\alpha^{\mathrm{untied}}$ (`proofs.tex:397-431`): when
$d > 0$, $N > 0$, $p, q > 0$, and $p + q \ne 1$, neither $\mathbf{H}_\alpha^{\mathrm{untied}}$
nor $-\mathbf{H}_\alpha^{\mathrm{untied}}$ is positive semidefinite. -/
theorem untiedHessianAlpha_indefinite {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q) (hpq : p + q ≠ 1)
    {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    ¬ (untiedHessianAlpha p q pVec).PosSemidef ∧
      ¬ (-untiedHessianAlpha p q pVec).PosSemidef := by
  have hpi := mul_pos (stationaryDist_pos hp₀ hq₀ 0) (stationaryDist_pos hp₀ hq₀ 1)
  refine ⟨fun hpsd ↦ ?_, fun hpsd ↦ ?_⟩
  · let u₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)
    have hu₀ : ⟪u₀, u₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]; simp [u₀, Pi.single_apply]
    let c := (1 / (N : ℝ)) * ∑ n : Fin N, ⟪pVec n - meanPosVec pVec, u₀⟫_ℝ ^ 2
    let t := (p + q - 1) / (c + 1); let va := t • u₀; let vb := -⟪meanPosVec pVec, va⟫_ℝ
    let v := Sum.elim (fun _ : Unit ↦ vb) (Sum.elim (fun j ↦ va j) (fun j ↦ (-u₀) j))
    have hnonneg := hpsd.dotProduct_mulVec_nonneg v
    have hquad : v ⬝ᵥ (untiedHessianAlpha p q pVec *ᵥ v) = stationaryDist p q 0 *
        stationaryDist p q 1 * (-((c + 2) * (p + q - 1) ^ 2 / (c + 1) ^ 2)) := by
      rw [untiedHessianAlpha_quadForm p q hN pVec vb va (-u₀)]
      simp_rw [show ∀ n : Fin N, (vb + ⟪pVec n, va⟫_ℝ) ^ 2 =
          t ^ 2 * ⟪pVec n - meanPosVec pVec, u₀⟫_ℝ ^ 2 from fun n ↦ by
          dsimp [vb, va]; rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right]; ring,
        ← Finset.mul_sum, show ⟪va, -u₀⟫_ℝ = -t by
          dsimp [va]; rw [inner_neg_right, real_inner_smul_left, hu₀]; ring]
      rw [show (1 / (N : ℝ)) * (t ^ 2 * ∑ n : Fin N, ⟪pVec n - meanPosVec pVec, u₀⟫_ℝ ^ 2) =
        t ^ 2 * c by dsimp [c]; ring]; dsimp [t]
      field_simp [show c + 1 ≠ 0 by linarith [show 0 ≤ c by positivity]]; ring
    rw [star_trivial] at hnonneg
    nlinarith [div_pos (mul_pos (by linarith [show 0 ≤ c by positivity] : 0 < c + 2)
      (sq_pos_iff.mpr (sub_ne_zero.mpr hpq))) (by positivity : 0 < (c + 1) ^ 2)]
  · let v := Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Sum.elim
      (fun j ↦ (0 : EuclideanSpace ℝ (Fin d)) j) (fun j ↦ (0 : EuclideanSpace ℝ (Fin d)) j))
    have hquad : v ⬝ᵥ (untiedHessianAlpha p q pVec *ᵥ v) =
        stationaryDist p q 0 * stationaryDist p q 1 := by
      simpa [v, Nat.cast_ne_zero.mpr hN.ne'] using untiedHessianAlpha_quadForm p q hN pVec 1 0 0
    have hnonneg := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, hquad, neg_nonneg] at hnonneg; linarith

/-- When $d > 0$, $N > 0$, $p, q > 0$, and $p + q \ne 1$, the untied Schur complement
`untiedSchurComplement` is not positive semidefinite (`proofs.tex:410-431`). -/
theorem untiedSchurComplement_not_posSemidef {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    (hpq : p + q ≠ 1) {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (pVec : Fin N → EuclideanSpace ℝ (Fin d)) :
    ¬ (untiedSchurComplement p q pVec).PosSemidef := by
  intro hpsd; obtain ⟨heq, hschur⟩ := untied_fromBlocks_schur p q hN pVec
  let B : Matrix Unit (Fin d ⊕ Fin d) ℝ := Matrix.replicateRow Unit (Sum.elim (meanPosVec pVec) 0)
  let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  have hblock := (Matrix.PosDef.fromBlocks₁₁ B _ Matrix.PosDef.one).mpr (hschur ▸ hpsd)
  have hpi := mul_pos (stationaryDist_pos hp₀ hq₀ 0) (stationaryDist_pos hp₀ hq₀ 1)
  exact (untiedHessianAlpha_indefinite hp₀ hq₀ hpq hN hd pVec).1 (heq ▸ hblock.smul hpi.le)

/-- Perturbing the bias $b$ strictly increases `untiedLoss` from `localMinUntied`, so
$\bar{\boldsymbol{\theta}}_\pi$ is never a local maximum. -/
theorem not_isLocalMax_untiedLoss_localMinUntied {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {N d m r : ℕ} (hN : 0 < N) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    ¬ IsLocalMax (untiedLoss p q) (localMinUntied p q pVec W_K W_Q W_V W_1) := by
  intro hmax; let θπbar := localMinUntied p q pVec W_K W_Q W_V W_1
  have hpq : p + q ≠ 0 := ne_of_gt (add_pos hp₀ hq₀)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hmax
  let t := min 1 (r₀ / 2); let δ : UntiedWeights N d m r := UntiedWeights.ofAlphaBeta t 0 0 0
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hr₀)
  have hδ_norm : ‖δ‖ = t := by
    nlinarith [norm_nonneg δ, show ‖δ‖ ^ 2 = t ^ 2 by rw [UntiedWeights.norm_sq_eq]; simp [δ]]
  have hle := @hball (θπbar + δ) (by
    rw [dist_eq_norm, add_sub_cancel_left, hδ_norm]
    exact (min_le_right 1 (r₀ / 2)).trans_lt (half_lt_self hr₀))
  have hpred (x n) : predProb (θπbar + δ) x n = Real.sigmoid (θπbar.b + t) := by
    rw [predProb_of_a_zero (by simp [θπbar, δ]),
      show (θπbar + δ).b = θπbar.b + t by simp [θπbar, δ]]
  have hloss_eq : untiedLoss p q (θπbar + δ) =
      InformationTheory.binaryKLDiv (stationaryDist p q 1) (Real.sigmoid (θπbar.b + t)) +
        stationaryEntropy p q := by
    have hterm (n : Fin N) : ∑ x : Fin (N + 1) → Fin 2, seqProb p q x *
        (bitVal (x n.succ) * Real.log (Real.sigmoid (θπbar.b + t)) + (1 - bitVal (x n.succ)) *
          Real.log (1 - Real.sigmoid (θπbar.b + t))) = -(InformationTheory.binaryKLDiv
          (stationaryDist p q 1) (Real.sigmoid (θπbar.b + t)) + stationaryEntropy p q) := by
      rw [expect_single_time hpq n.succ (fun s ↦ bitVal s * Real.log (Real.sigmoid (θπbar.b + t))
        + (1 - bitVal s) * Real.log (1 - Real.sigmoid (θπbar.b + t))), Fin.sum_univ_two]
      simp only [Fin.isValue, bitVal_zero, bitVal_one, zero_mul, sub_zero, one_mul, zero_add,
        sub_self, add_zero]
      rw [add_comm (stationaryDist p q 0 * _), ← stationaryDist_one_sub_one hpq,
        ← neg_neg (stationaryDist p q 1 * _ + _),
        bernoulliCrossEntropy_eq_binaryKLDiv_add_binEntropy (Real.sigmoid_pos _)
          (Real.sigmoid_lt_one _), stationaryEntropy_eq_binEntropy hpq]
    rw [untiedLoss_def]; simp_rw [hpred, hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hN.ne']
  have hne : stationaryDist p q 1 ≠ Real.sigmoid (θπbar.b + t) := by
    rw [← show Real.sigmoid θπbar.b = stationaryDist p q 1 by
      rw [localMinUntied_b, sigmoid_log_div hp₀ hq₀, stationaryDist_one]]
    exact (Real.sigmoid_lt (by linarith)).ne
  have hπ1 : stationaryDist p q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(stationaryDist_pos hp₀ hq₀ 1).le, (stationaryDist_lt_one hp₀ hq₀ 1).le⟩
  have hsig := Set.mem_Ioo.mpr ⟨Real.sigmoid_pos (θπbar.b + t), Real.sigmoid_lt_one _⟩
  have hkl_pos := lt_of_le_of_ne (InformationTheory.binaryKLDiv_nonneg hπ1 hsig)
    fun hz ↦ hne ((InformationTheory.binaryKLDiv_eq_zero_iff hπ1 hsig).mp hz.symm)
  rw [hloss_eq, untiedLoss_localMinUntied hp₀ hq₀ hN] at hle; linarith

private lemma untied_saddle_bce_bound {y b₀ π₀ π₁ pn bval K M E_c t : ℝ}
    (hπ₀₁ : 0 ≤ π₀ * π₁) (hsig : Real.sigmoid b₀ = π₁)
    (hsig_prod : Real.sigmoid b₀ * (1 - Real.sigmoid b₀) = π₀ * π₁)
    (hb0 : 0 ≤ bval) (hb1 : bval ≤ 1) (hK : 0 < K) (hM : |pn| ≤ M - K)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hEc : E_c = π₀ * π₁ * K ^ 2 + M ^ 3) :
    binaryCrossEntropyLogit y (b₀ + (t * pn - K * bval * t ^ 2)) - binaryCrossEntropyLogit y b₀ ≤
      -(y - π₁) * (t * pn - K * bval * t ^ 2) + (π₀ * π₁ * pn ^ 2 * t ^ 2 + E_c * t ^ 3) := by
  set η := t * pn - K * bval * t ^ 2
  have htay := (abs_le.mp (abs_binaryCrossEntropyLogit_taylor y b₀ η)).2
  rw [hsig_prod, hsig] at htay
  have hsq : η ^ 2 ≤ 2 * pn ^ 2 * t ^ 2 + 2 * K ^ 2 * t ^ 4 := by
    have hb2 : bval ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (t * pn + K * bval * t ^ 2),
      mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ K ^ 2 * t ^ 4)]
  have habs : |η| ≤ M * t := (abs_sub _ _).trans (by
    have hK_bd : |K * bval * t ^ 2| ≤ K * t := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hb1 hK.le, mul_nonneg hK.le (sq_nonneg t),
        mul_nonneg hK.le ht0.le]
    have hp_bd : |t * pn| ≤ (M - K) * t := by rw [abs_mul, abs_of_pos ht0]; nlinarith
    linarith)
  have hcube : (1 / 6 : ℝ) * |η| ^ 3 ≤ M ^ 3 * t ^ 3 := by
    have hM0 : 0 ≤ M := by linarith [abs_nonneg pn]
    linarith [pow_le_pow_left₀ (abs_nonneg η) habs 3, show 0 ≤ (M * t) ^ 3 by positivity,
      show (M * t) ^ 3 = M ^ 3 * t ^ 3 by ring]
  have hErr : π₀ * π₁ * K ^ 2 * t ^ 4 + (1 / 6 : ℝ) * |η| ^ 3 ≤ E_c * t ^ 3 := by
    rw [hEc]; nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg ht0.le 3] :
      t ^ 4 ≤ t ^ 3) (by positivity : 0 ≤ π₀ * π₁ * K ^ 2)]
  linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2⁻¹ * (π₀ * π₁))]

/-- When $d > 0$, $N > 0$, $(p, q) \in (0, 1)^2$, and $p + q > 1$, perturbing
$(\mathbf{a}, \mathbf{e})$ along $\delta = (0, \mathbf{v}_0, -K \mathbf{v}_0, 0)$ yields strict
quadratic decrease $L(\bar{\boldsymbol{\theta}}_\pi + t \delta) < L(\bar{\boldsymbol{\theta}}
_\pi)$, proving $\bar{\boldsymbol{\theta}}_\pi$ is not a local minimum. -/
theorem not_isLocalMin_untiedLoss_localMinUntied {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    ¬ IsLocalMin (untiedLoss p q) (localMinUntied p q pVec W_K W_Q W_V W_1) := by
  intro hmin; let θπbar := localMinUntied p q pVec W_K W_Q W_V W_1
  have hpq_ne : p + q ≠ 0 := ne_of_gt (add_pos hp₀ hq₀)
  let π₀ := stationaryDist p q 0; let π₁ := stationaryDist p q 1
  have hπ₀₁ := mul_pos (stationaryDist_pos hp₀ hq₀ 0) (stationaryDist_pos hp₀ hq₀ 1)
  let i₀ : Fin d := ⟨0, hd⟩; let v₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i₀ 1)
  have hv₀_inner (w : EuclideanSpace ℝ (Fin d)) : ⟪v₀, w⟫_ℝ = w i₀ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, v₀, Pi.single_apply]
  have hv₀_self : ⟪v₀, v₀⟫_ℝ = 1 := by rw [hv₀_inner]; simp [v₀]
  have hv₀_norm : ‖v₀‖ = 1 := by
    nlinarith [norm_nonneg v₀, show ‖v₀‖ ^ 2 = 1 by rw [← real_inner_self_eq_norm_sq, hv₀_self]]
  let C_p := (1 / (N : ℝ)) * ∑ n : Fin N, (pVec n i₀) ^ 2
  let K := (C_p + 1) / (p + q - 1)
  have hK_pos : 0 < K := div_pos (by dsimp [C_p]; positivity) (by linarith)
  have hK_eq : K * (p + q - 1) = C_p + 1 := div_mul_cancel₀ _ (by linarith)
  let δ : UntiedWeights N d m r := ⟨(-K) • v₀, 0, 0, 0, 0, 0, 0, 0, 0, v₀⟩
  let M := ‖θπbar‖ + K; let E_c := π₀ * π₁ * K ^ 2 + M ^ 3
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  let t := min (1 / 2 : ℝ) (min ((π₀ * π₁) / (2 * (E_c + 1))) (r₀ / (2 * (‖δ‖ + 1))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (div_pos hπ₀₁ (by dsimp [E_c]; positivity))
    (div_pos hr₀ (by positivity)))
  have ht_err : E_c * t ≤ 2⁻¹ * (π₀ * π₁) :=
    ((mul_le_mul_of_nonneg_right (by linarith : E_c ≤ E_c + 1) ht_pos.le).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
        (by positivity))).trans_eq (by field_simp [show E_c + 1 ≠ 0 by dsimp [E_c]; positivity])
  have hle := @hball (θπbar + t • δ) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
    exact ((mul_le_mul_of_nonneg_left (by linarith : ‖δ‖ ≤ ‖δ‖ + 1) ht_pos.le).trans
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity))).trans_lt
      (lt_of_eq_of_lt (by field_simp [show ‖δ‖ + 1 ≠ 0 by positivity]) (half_lt_self hr₀)))
  let θ := θπbar + t • δ
  have hsig : Real.sigmoid θπbar.b = π₁ := by
    simp [θπbar, π₁, stationaryDist_one, sigmoid_log_div hp₀ hq₀]
  have hsig_prod : Real.sigmoid θπbar.b * (1 - Real.sigmoid θπbar.b) = π₀ * π₁ := by
    rw [hsig, stationaryDist_one_sub_one hpq_ne]; ring
  have hlogit (x : Fin (N + 1) → Fin 2) (n : Fin N) : logit θ (initSeq x) n =
      θπbar.b + (t * pVec n i₀ - K * bitVal (x n.castSucc) * t ^ 2) := by
    have ⟨ha, hp, hWO, hW2, hb⟩ : θ.a = t • v₀ ∧ θ.p = pVec ∧ θ.W_O = 0 ∧ θ.W_2 = 0 ∧
        θ.b = θπbar.b := by simp [θ, θπbar, δ]
    rw [logit_def, ffOut_def, attnOut_of_W_O_zero hWO, embedVec_def, ha,
      show θ.e = (-(t * K)) • v₀ by simp [θ, θπbar, δ, smul_smul, neg_smul], hp, hW2, hb,
      map_zero, initSeq_apply]
    simp only [LinearMap.zero_apply, add_zero, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hv₀_self, hv₀_inner]; ring
  have hsum_prob : ∑ x : Fin (N + 1) → Fin 2, seqProb p q x = 1 := sum_seqProb_eq_one hpq_ne
  have hp_bd (n : Fin N) : |pVec n i₀| ≤ M - K := by
    have hp_le := θπbar.norm_p_apply_le n; rw [localMinUntied_p] at hp_le
    rw [← hv₀_inner (pVec n), show M - K = ‖θπbar‖ by dsimp [M]; ring]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hv₀_norm, one_mul]; exact hp_le)
  have hterm_upper (n : Fin N) :
      ∑ x : Fin (N + 1) → Fin 2, seqProb p q x * (binaryCrossEntropyLogit (bitVal (x n.succ))
        (logit θ (initSeq x) n) - binaryCrossEntropyLogit (bitVal (x n.succ)) θπbar.b) ≤
      (-π₀ * π₁ * (C_p + 1) + π₀ * π₁ * (pVec n i₀) ^ 2) * t ^ 2 + E_c * t ^ 3 := by
    have hpt (x : Fin (N + 1) → Fin 2) :
        binaryCrossEntropyLogit (bitVal (x n.succ)) (logit θ (initSeq x) n) -
          binaryCrossEntropyLogit (bitVal (x n.succ)) θπbar.b ≤
        -(bitVal (x n.succ) - π₁) * (t * pVec n i₀ - K * bitVal (x n.castSucc) * t ^ 2) +
          (π₀ * π₁ * (pVec n i₀) ^ 2 * t ^ 2 + E_c * t ^ 3) :=
      (hlogit x n).symm ▸ untied_saddle_bce_bound (hπ₀₁.le : 0 ≤ π₀ * π₁) hsig hsig_prod
        (bitVal_nonneg _) (bitVal_le_one _) hK_pos (hp_bd n) ht_pos
        ((min_le_left _ _).trans (by norm_num)) (rfl : E_c = π₀ * π₁ * K ^ 2 + M ^ 3)
    refine (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hpt x) (seqProb_pos hp₀ hp₁ hq₀ hq₁ x).le).trans_eq ?_
    simp_rw [show ∀ x : Fin (N + 1) → Fin 2, seqProb p q x * (-(bitVal (x n.succ) - π₁) *
        (t * pVec n i₀ - K * bitVal (x n.castSucc) * t ^ 2) +
        (π₀ * π₁ * (pVec n i₀) ^ 2 * t ^ 2 + E_c * t ^ 3)) =
        -(t * pVec n i₀) * (seqProb p q x * (bitVal (x n.succ) - π₁)) +
        (K * t ^ 2) * (seqProb p q x * ((bitVal (x n.succ) - π₁) * bitVal (x n.castSucc))) +
        (π₀ * π₁ * (pVec n i₀) ^ 2 * t ^ 2 + E_c * t ^ 3) * seqProb p q x from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum_prob, mul_one]
    dsimp [π₀, π₁]; rw [expect_next_sub_stationary_eq_zero hpq_ne n,
      expect_next_sub_stationary_mul_curr hpq_ne n, mul_zero, zero_add, show K * t ^ 2 *
      (-stationaryDist p q 0 * stationaryDist p q 1 * (p + q - 1)) =
      -(stationaryDist p q 0 * stationaryDist p q 1) * (K * (p + q - 1)) * t ^ 2 by ring,
      hK_eq]; ring
  have hloss_sub : untiedLoss p q θ - untiedLoss p q θπbar = (1 / (N : ℝ)) * ∑ n : Fin N,
      ∑ x : Fin (N + 1) → Fin 2, seqProb p q x * (binaryCrossEntropyLogit (bitVal (x n.succ))
        (logit θ (initSeq x) n) - binaryCrossEntropyLogit (bitVal (x n.succ)) θπbar.b) := by
    rw [untiedLoss_eq_binaryCrossEntropyLogit, untiedLoss_eq_binaryCrossEntropyLogit]
    simp only [← mul_sub, ← Finset.sum_sub_distrib, show ∀ x n, logit θπbar x n = θπbar.b from
      fun x n ↦ logit_of_a_zero (localMinUntied_a p q pVec W_K W_Q W_V W_1) x n]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun n _ ↦
    hterm_upper n) (by positivity : (0 : ℝ) ≤ 1 / N)
  rw [← hloss_sub] at hsum; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hsum_eq : (1 / (N : ℝ)) * (((N : ℝ) * (-π₀ * π₁ * (C_p + 1)) + π₀ * π₁ * ∑ n : Fin N,
      (pVec n i₀) ^ 2) * t ^ 2 + (N : ℝ) * (E_c * t ^ 3)) = (-(π₀ * π₁) + E_c * t) * t ^ 2 := by
    dsimp [C_p]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
  linarith [mul_neg_of_neg_of_pos (by linarith : -(π₀ * π₁) + E_c * t < 0) (sq_pos_of_pos ht_pos)]

/-- Theorem 3 (`thm:localmin_notie`, `firstorder.tex:101-104`, `proofs.tex:381-432`): when
$d > 0$, $N > 0$, $(p, q) \in (0, 1)^2$, and $p + q > 1$, the canonical untied extension
$\bar{\boldsymbol{\theta}}_\pi = (\boldsymbol{\theta}_\pi, \mathbf{a}_\pi)$ is a stationary
saddle point of `untiedLoss p q` (`HasGradientAt ... 0`, `¬ IsLocalMin`, `¬ IsLocalMax`) with
indefinite Hessian $\mathbf{H}_\alpha^{\mathrm{untied}}$, while preserving properties (ii)--(iv)
and strict suboptimality `entropyRate p q < untiedLoss p q θπbar`. -/
theorem isSaddlePoint_localMinUntied {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (pVec : Fin N → EuclideanSpace ℝ (Fin d))
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θπbar := localMinUntied p q pVec W_K W_Q W_V W_1
    HasGradientAt (untiedLoss p q) 0 θπbar ∧
      ¬ IsLocalMin (untiedLoss p q) θπbar ∧
      ¬ IsLocalMax (untiedLoss p q) θπbar ∧
      (¬ (untiedHessianAlpha p q pVec).PosSemidef ∧
        ¬ (-untiedHessianAlpha p q pVec).PosSemidef) ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θπbar x n = stationaryDist p q 1) ∧
      untiedLoss p q θπbar = stationaryEntropy p q ∧
      entropyRate p q < untiedLoss p q θπbar :=
  ⟨hasGradientAt_untiedLoss_localMinUntied_zero hp₀ hq₀ pVec W_K W_Q W_V W_1,
   not_isLocalMin_untiedLoss_localMinUntied hp₀ hp₁ hq₀ hq₁ hpq hN hd pVec W_K W_Q W_V W_1,
   not_isLocalMax_untiedLoss_localMinUntied hp₀ hq₀ hN pVec W_K W_Q W_V W_1,
   untiedHessianAlpha_indefinite hp₀ hq₀ (ne_of_gt hpq) hN hd pVec,
   predProb_localMinUntied hp₀ hq₀ pVec W_K W_Q W_V W_1,
   untiedLoss_localMinUntied hp₀ hq₀ hN pVec W_K W_Q W_V W_1,
   (untiedLoss_localMinUntied hp₀ hq₀ hN pVec W_K W_Q W_V W_1).symm ▸
     entropyRate_lt_stationaryEntropy_of_one_lt hp₀ hp₁ hq₀ hq₁ hpq⟩

/-! ### 6. Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness with $(N, d, m, r) = (2, 2, 2, 2)$,
$(p, q) = (3/4, 3/4)$ ($p + q = 3/2 > 1$), and nonzero positional embeddings and backbone
weights, simultaneously instantiating Theorem 1 (`globalMinTiedGt`), Theorem 2 (`localMinTied`,
strict suboptimality, positive-definite Hessian, `IsLocalMin`, `HasGradientAt ... 0`), and
Theorem 3 (`localMinUntied` saddle point). -/
theorem intendedDomain_localOptima_witness :
    let p : ℝ := 3 / 4; let q : ℝ := 3 / 4
    let pVec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ if n = 0 then onesVec 2 else (2 : ℝ) • onesVec 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := onesMat 2 2
    let θStar := globalMinTiedGt p q 2 2 2 2 M M M
    let θπ := localMinTied p q pVec M M M M
    let θπbar := localMinUntied p q pVec M M M M
    (pVec ≠ 0 ∧ M ≠ 0) ∧
      tiedLoss p q θStar = entropyRate p q ∧
      tiedLoss p q θStar < tiedLoss p q θπ ∧
      (hessianAlpha p q pVec).PosDef ∧
      IsLocalMin (tiedLoss p q) θπ ∧
      HasGradientAt (tiedLoss p q) 0 θπ ∧
      HasGradientAt (untiedLoss p q) 0 θπbar ∧
      ¬ IsLocalMin (untiedLoss p q) θπbar ∧
      ¬ IsLocalMax (untiedLoss p q) θπbar ∧
      (¬ (untiedHessianAlpha p q pVec).PosSemidef ∧
        ¬ (-untiedHessianAlpha p q pVec).PosSemidef) := by
  intro p q pVec M θStar θπ θπbar
  have ⟨hp₀, hp₁, hq₀, hq₁, hpq⟩ : 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 1 < p + q := by norm_num
  have h2 : 0 < 2 := Nat.zero_lt_two
  have hs := isSaddlePoint_localMinUntied hp₀ hp₁ hq₀ hq₁ hpq h2 h2 pVec M M M M
  exact ⟨⟨fun h ↦ by have h0 := congr_arg (fun f ↦ (f 0) 0) h; simp [pVec, onesVec_apply] at h0,
      fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; simp [M, onesMat_apply] at h0⟩,
    (globalMinTiedGt_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq h2 h2 h2 M M M).2.2.1,
    tiedLoss_globalMinTiedGt_lt_localMinTied hp₀ hp₁ hq₀ hq₁ hpq h2 h2 h2 pVec M M M M,
    hessianAlpha_posDef hp₀ hq₀ hpq h2 pVec,
    (isLocalMin_localMinTied hp₀ hp₁ hq₀ hq₁ hpq h2 pVec M M M M).1,
    hasGradientAt_tiedLoss_localMinTied_zero hp₀ hq₀ pVec M M M M,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

end Papers.arxiv_2402_04161
