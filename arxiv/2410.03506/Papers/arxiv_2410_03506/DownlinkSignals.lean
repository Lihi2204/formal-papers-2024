module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.ChannelEstimation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Downlink Signal Model and UatF SINR Analysis

This module formalizes the deterministic Section II-B and Proposition 1 algebraic identities,
power bounds, closed-form UatF SINR/SE derivations, and shared-pilot multicast coherent gain
discrepancy analysis for `arXiv:2410.03506v1`:

1. **Downlink transmitted signal, power constraint, and received signal decomposition**
   (Equations (6)–(9)): equivalence of the received signals $r_u$ and $r_{m,k}$ with the sum of
   AP inner products $\sum_{n \in \mathcal{N}} \mathbf{c}_{n,u}^T \boldsymbol{x}_n + w_u$ and
   $\sum_{n \in \mathcal{N}} \mathbf{t}_{n,m,k}^T \boldsymbol{x}_n + w_{m,k}$, decomposition into
   desired signal, inter-user/inter-group interference, cross-service interference, and noise,
   the symbol-averaged transmit power `apSymbolAveragedPower`, and the second-moment per-AP
   transmit power identity (Equation (7)).
2. **Use-and-Then-Forget (UatF) SINR and SE derivation** (Proposition 1, Equations (10)–(11)):
   closed-form UatF variance cancellation (`uatf_unicast_self_var_add_err_var` and
   `uatf_multicast_self_var_add_err_var`, giving
   $L \gamma_{n,u}^2 + L (\beta_{n,u} - \gamma_{n,u}) \gamma_{n,u} = L \beta_{n,u} \gamma_{n,u}$
   and $\frac{\xi_{n,m,k}}{\zeta_{n,m}} L \zeta_{n,m}^2 + L (\lambda_{n,m,k} - \xi_{n,m,k})$
   $\zeta_{n,m} = L \lambda_{n,m,k} \zeta_{n,m}$), derivation of `unicastSINR`, `multicastSINR`,
   and `multicastSINRCoherent`, and non-negativity and strict monotonicity of SINR and spectral
   efficiency.
3. **Discrepancy analysis for shared-pilot multicast coherent gain**: factorization of
   $\xi_{n,m,k} \zeta_{n,m}$ and $L \sqrt{\xi_{n,m,k} \zeta_{n,m}}$ as sums of cross-correlations,
   coincidence of `multicastSINRCoherent` with `multicastSINR` when $|\mathcal{K}_m| = 1$, and an
   explicit two-user counterexample showing `multicastSINRCoherent = 4 * multicastSINR`.

## Source correspondence

- `Globecom.tex`, lines 375–427 (`arXiv:2410.03506v1`): Equations (4)–(11) and Proposition 1.

## Main declarations

- `Papers.arxiv_2410_03506.unicastReceivedSignal_eq_sum_apTransmitSignal`,
  `Papers.arxiv_2410_03506.unicastReceivedSignal_decomp`,
  `Papers.arxiv_2410_03506.multicastReceivedSignal_eq_sum_apTransmitSignal`,
  `Papers.arxiv_2410_03506.multicastReceivedSignal_decomp`,
  `Papers.arxiv_2410_03506.apSymbolAveragedPower_eq`,
  `Papers.arxiv_2410_03506.apTransmitPower_secondMoment_eq`,
  `Papers.arxiv_2410_03506.apTransmitPower_le_iff`
- `Papers.arxiv_2410_03506.uatf_unicast_self_var_add_err_var`,
  `Papers.arxiv_2410_03506.uatf_multicast_self_var_add_err_var`,
  `Papers.arxiv_2410_03506.unicastSINR_eq_uatf_quotient`,
  `Papers.arxiv_2410_03506.multicastSINR_eq_uatf_quotient`,
  `Papers.arxiv_2410_03506.multicastSINRCoherent_eq_uatf_quotient`,
  `Papers.arxiv_2410_03506.multicastCoherentMeanGain_eq_sum`,
  `Papers.arxiv_2410_03506.multicastSINRCoherent_eq_multicastSINR_of_subsingleton`,
  `Papers.arxiv_2410_03506.multicastSINRCoherent_gt_multicastSINR_counterexample`
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

section DownlinkSignals

variable {N U M : Type*} {K : M → Type*}

/-! ### Downlink Transmitted Signal, Power Constraint, and Received Signal Decomposition -/

/-- Additivity of `vecTransposeMul` in its second argument. -/
theorem vecTransposeMul_add_right {L : ℕ} (c x y : Fin L → ℂ) :
    vecTransposeMul c (fun l ↦ x l + y l) = vecTransposeMul c x + vecTransposeMul c y := by
  simp_rw [vecTransposeMul_def, mul_add]
  exact Finset.sum_add_distrib

/-- Linearity of `vecTransposeMul` over finite sums in its second argument. -/
theorem vecTransposeMul_sum_right {ι : Type*} [Fintype ι] {L : ℕ}
    (c : Fin L → ℂ) (f : ι → Fin L → ℂ) :
    vecTransposeMul c (fun l ↦ ∑ i : ι, f i l) = ∑ i : ι, vecTransposeMul c (f i) := by
  simp_rw [vecTransposeMul_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Scalar homogeneity of `vecTransposeMul` in its second argument. -/
theorem vecTransposeMul_smul_right {L : ℕ} (c : Fin L → ℂ) (s : ℂ) (x : Fin L → ℂ) :
    vecTransposeMul c (fun l ↦ s * x l) = s * vecTransposeMul c x := by
  simp only [vecTransposeMul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ ↦ by ring)

private lemma vecTransposeMul_apTransmitSignal_expand [Fintype U] [Fintype M] {L : ℕ}
    (p_dl : ℝ) (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (v : Fin L → ℂ) (c_hat_n : U → Fin L → ℂ) (t_hat_n : M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) :
    vecTransposeMul v (apTransmitSignal p_dl a_n a_mc_n η_n η_mc_n c_hat_n t_hat_n q q_mc) =
      (Real.sqrt p_dl : ℂ) *
        (∑ u' : U, (a_n u' * Real.sqrt (η_n u') : ℂ) *
          vecTransposeMul v (fun l ↦ star (c_hat_n u' l)) * q u') +
      (Real.sqrt p_dl : ℂ) *
        (∑ m : M, (a_mc_n m * Real.sqrt (η_mc_n m) : ℂ) *
          vecTransposeMul v (fun l ↦ star (t_hat_n m l)) * q_mc m) := by
  have h_eta :
      apTransmitSignal p_dl a_n a_mc_n η_n η_mc_n c_hat_n t_hat_n q q_mc =
        fun l ↦
          (Real.sqrt p_dl : ℂ) *
            ∑ u : U, (a_n u * Real.sqrt (η_n u) : ℂ) * star (c_hat_n u l) * q u +
          (Real.sqrt p_dl : ℂ) *
            ∑ m : M, (a_mc_n m * Real.sqrt (η_mc_n m) : ℂ) * star (t_hat_n m l) * q_mc m :=
    funext (apTransmitSignal_apply p_dl a_n a_mc_n η_n η_mc_n c_hat_n t_hat_n q q_mc)
  rw [h_eta, vecTransposeMul_add_right, vecTransposeMul_smul_right, vecTransposeMul_smul_right,
    vecTransposeMul_sum_right, vecTransposeMul_sum_right]
  congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl (fun _ _ ↦ ?_) <;>
    simp only [vecTransposeMul_def, Finset.mul_sum, Finset.sum_mul] <;>
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- Summing $\sum_{n \in \mathcal{N}} \mathbf{c}_{n,u}^T \boldsymbol{x}_n + w_u$ across all APs
recovers `unicastReceivedSignal`. -/
theorem unicastReceivedSignal_eq_sum_apTransmitSignal [Fintype N] [Fintype U] [Fintype M]
    {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (c : N → U → Fin L → ℂ) (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_u : ℂ) (u : U) :
    (∑ n : N, vecTransposeMul (c n u)
      (apTransmitSignal p_dl (a n) (a_mc n) (η n) (η_mc n) (c_hat n) (t_hat n) q q_mc)) + w_u =
      unicastReceivedSignal p_dl a a_mc η η_mc c c_hat t_hat q q_mc w_u u := by
  rw [unicastReceivedSignal_def]
  simp_rw [vecTransposeMul_apTransmitSignal_expand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1; congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

/-- Decomposition of the downlink received signal $r_u$ at unicast user $u$ into desired signal
($u' = u$), inter-user unicast interference ($u' \ne u$), multicast interference, and noise. -/
theorem unicastReceivedSignal_decomp [Fintype N] [Fintype U] [Fintype M] [DecidableEq U]
    {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (c : N → U → Fin L → ℂ) (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_u : ℂ) (u : U) :
    unicastReceivedSignal p_dl a a_mc η η_mc c c_hat t_hat q q_mc w_u u =
      (Real.sqrt p_dl : ℂ) *
        (∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
          vecTransposeMul (c n u) (fun l ↦ star (c_hat n u l)) * q u) +
      (Real.sqrt p_dl : ℂ) *
        (∑ u' ∈ Finset.univ.erase u, ∑ n : N, (a n u' * Real.sqrt (η n u') : ℂ) *
          vecTransposeMul (c n u) (fun l ↦ star (c_hat n u' l)) * q u') +
      (Real.sqrt p_dl : ℂ) *
        (∑ m : M, ∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
          vecTransposeMul (c n u) (fun l ↦ star (t_hat n m l)) * q_mc m) +
      w_u := by
  rw [unicastReceivedSignal_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), mul_add]

/-- Summing $\sum_{n \in \mathcal{N}} \mathbf{t}_{n,m,k}^T \boldsymbol{x}_n + w_{m,k}$ across all
APs recovers `multicastReceivedSignal`. -/
theorem multicastReceivedSignal_eq_sum_apTransmitSignal [Fintype N] [Fintype U] [Fintype M]
    {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (t : ∀ _n : N, ∀ m : M, K m → Fin L → ℂ)
    (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_mk : ℂ) (m : M) (k : K m) :
    (∑ n : N, vecTransposeMul (t n m k)
      (apTransmitSignal p_dl (a n) (a_mc n) (η n) (η_mc n) (c_hat n) (t_hat n) q q_mc)) + w_mk =
      multicastReceivedSignal p_dl a a_mc η η_mc t c_hat t_hat q q_mc w_mk m k := by
  rw [multicastReceivedSignal_def]
  simp_rw [vecTransposeMul_apTransmitSignal_expand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    add_comm ((Real.sqrt p_dl : ℂ) * _)]
  congr 1; congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

/-- Decomposition of the downlink received signal $r_{m,k}$ at multicast user $k \in \mathcal{K}_m$
into desired multicast signal ($m' = m$), inter-group multicast interference ($m' \ne m$),
unicast interference, and noise. -/
theorem multicastReceivedSignal_decomp [Fintype N] [Fintype U] [Fintype M] [DecidableEq M]
    {L : ℕ} (p_dl : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (t : ∀ _n : N, ∀ m : M, K m → Fin L → ℂ)
    (c_hat : N → U → Fin L → ℂ) (t_hat : N → M → Fin L → ℂ)
    (q : U → ℂ) (q_mc : M → ℂ) (w_mk : ℂ) (m : M) (k : K m) :
    multicastReceivedSignal p_dl a a_mc η η_mc t c_hat t_hat q q_mc w_mk m k =
      (Real.sqrt p_dl : ℂ) *
        (∑ n : N, (a_mc n m * Real.sqrt (η_mc n m) : ℂ) *
          vecTransposeMul (t n m k) (fun l ↦ star (t_hat n m l)) * q_mc m) +
      (Real.sqrt p_dl : ℂ) *
        (∑ m' ∈ Finset.univ.erase m, ∑ n : N, (a_mc n m' * Real.sqrt (η_mc n m') : ℂ) *
          vecTransposeMul (t n m k) (fun l ↦ star (t_hat n m' l)) * q_mc m') +
      (Real.sqrt p_dl : ℂ) *
        (∑ u : U, ∑ n : N, (a n u * Real.sqrt (η n u) : ℂ) *
          vecTransposeMul (t n m k) (fun l ↦ star (c_hat n u l)) * q u) +
      w_mk := by
  rw [multicastReceivedSignal_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
    mul_add]

/-- Symbol-averaged transmit power $\sum_u \|\sqrt{p_{\mathrm{dl}}} a_{n,u} \sqrt{\eta_{n,u}}
\mathbf{\hat{c}}_{n,u}^*\|^2 + \sum_m \|\sqrt{p_{\mathrm{dl}}} \bar{a}_{n,m}
\sqrt{\bar{\eta}_{n,m}} \mathbf{\hat{t}}_{n,m}^*\|^2$ at the $n$-th AP under uncorrelated
unit-variance data symbols $\mathbb{E}[|q_u|^2] = \mathbb{E}[|\bar{q}_m|^2] = 1$. -/
noncomputable def apSymbolAveragedPower [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (c_hat_n : U → Fin L → ℂ) (t_hat_n : M → Fin L → ℂ) : ℝ :=
  ∑ u : U, complexVecNormSq
    (fun l ↦ ((Real.sqrt p_dl * (a_n u * Real.sqrt (η_n u)) : ℝ) : ℂ) * star (c_hat_n u l)) +
  ∑ m : M, complexVecNormSq
    (fun l ↦
      ((Real.sqrt p_dl * (a_mc_n m * Real.sqrt (η_mc_n m)) : ℝ) : ℂ) * star (t_hat_n m l))

/-- Definitional expansion of `apSymbolAveragedPower`. -/
lemma apSymbolAveragedPower_def [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (c_hat_n : U → Fin L → ℂ) (t_hat_n : M → Fin L → ℂ) :
    apSymbolAveragedPower p_dl a_n a_mc_n η_n η_mc_n c_hat_n t_hat_n =
      ∑ u : U, complexVecNormSq
        (fun l ↦
          ((Real.sqrt p_dl * (a_n u * Real.sqrt (η_n u)) : ℝ) : ℂ) * star (c_hat_n u l)) +
      ∑ m : M, complexVecNormSq
        (fun l ↦
          ((Real.sqrt p_dl * (a_mc_n m * Real.sqrt (η_mc_n m)) : ℝ) : ℂ) *
            star (t_hat_n m l)) := by rfl

/-- For $p_{\mathrm{dl}} \ge 0$ and non-negative power control coefficients $\eta_{n,u},
\bar{\eta}_{n,m} \ge 0$, `apSymbolAveragedPower` simplifies to
$p_{\mathrm{dl}} \sum_u a_{n,u}^2 \eta_{n,u} \|\mathbf{\hat{c}}_{n,u}\|^2 +
p_{\mathrm{dl}} \sum_m \bar{a}_{n,m}^2 \bar{\eta}_{n,m} \|\mathbf{\hat{t}}_{n,m}\|^2$. -/
theorem apSymbolAveragedPower_eq [Fintype U] [Fintype M] {L : ℕ} (p_dl : ℝ)
    (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (c_hat_n : U → Fin L → ℂ) (t_hat_n : M → Fin L → ℂ)
    (hp : 0 ≤ p_dl) (hη : ∀ u, 0 ≤ η_n u) (hη_mc : ∀ m, 0 ≤ η_mc_n m) :
    apSymbolAveragedPower p_dl a_n a_mc_n η_n η_mc_n c_hat_n t_hat_n =
      p_dl * ∑ u : U, (a_n u) ^ 2 * η_n u * complexVecNormSq (c_hat_n u) +
      p_dl * ∑ m : M, (a_mc_n m) ^ 2 * η_mc_n m * complexVecNormSq (t_hat_n m) := by
  rw [apSymbolAveragedPower_def]
  simp_rw [complexVecNormSq_real_smul, complexVecNormSq_star]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun u _ ↦ ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt (hη u)]
    ring
  · refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt (hη_mc m)]
    ring

/-- Second-moment per-AP transmit power identity: taking expectation over the $L$ antennas with
per-antenna estimator variances $\mathbb{E}[|\hat{c}_{n,u,l}|^2] = \gamma_{n,u}$ and
$\mathbb{E}[|\hat{t}_{n,m,l}|^2] = \zeta_{n,m}$ yields
$\mathbb{E}[\|\boldsymbol{x}_n\|^2] = p_{\mathrm{dl}} \cdot
\mathrm{apNormalizedPowerLHS}(L, a_n, \bar{a}_n, \eta_n, \bar{\eta}_n, \gamma_n, \zeta_n)$. -/
theorem apTransmitPower_secondMoment_eq [Fintype U] [Fintype M] (L : ℕ) (p_dl : ℝ)
    (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (γ_n : U → ℝ) (ζ_n : M → ℝ)
    (hη : ∀ u, 0 ≤ η_n u) (hη_mc : ∀ m, 0 ≤ η_mc_n m) :
    (∑ _l : Fin L,
      (p_dl * ∑ u : U, (a_n u * Real.sqrt (η_n u)) ^ 2 * γ_n u +
       p_dl * ∑ m : M, (a_mc_n m * Real.sqrt (η_mc_n m)) ^ 2 * ζ_n m)) =
      p_dl * apNormalizedPowerLHS (L : ℝ) a_n a_mc_n η_n η_mc_n γ_n ζ_n := by
  rw [apNormalizedPowerLHS_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h_u :
      (∑ u : U, (a_n u * Real.sqrt (η_n u)) ^ 2 * γ_n u) =
      ∑ u : U, (a_n u) ^ 2 * η_n u * γ_n u := by
    refine Finset.sum_congr rfl (fun u _ ↦ ?_)
    rw [mul_pow, Real.sq_sqrt (hη u)]
  have h_m :
      (∑ m : M, (a_mc_n m * Real.sqrt (η_mc_n m)) ^ 2 * ζ_n m) =
      ∑ m : M, (a_mc_n m) ^ 2 * η_mc_n m * ζ_n m := by
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [mul_pow, Real.sq_sqrt (hη_mc m)]
  rw [h_u, h_m]
  ring

/-- For $p_{\mathrm{dl}} > 0$, the AP transmit power constraint
$\mathbb{E}[\|\boldsymbol{x}_n\|^2] \le p_{\mathrm{dl}}$ is equivalent to
$\mathrm{apNormalizedPowerLHS} \le 1$. -/
theorem apTransmitPower_le_iff [Fintype U] [Fintype M] (L p_dl : ℝ)
    (a_n : U → ℝ) (a_mc_n : M → ℝ) (η_n : U → ℝ) (η_mc_n : M → ℝ)
    (γ_n : U → ℝ) (ζ_n : M → ℝ) (hp : 0 < p_dl) :
    p_dl * apNormalizedPowerLHS L a_n a_mc_n η_n η_mc_n γ_n ζ_n ≤ p_dl ↔
      apNormalizedPowerLHS L a_n a_mc_n η_n η_mc_n γ_n ζ_n ≤ 1 := by
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hp
  · intro h
    calc
      p_dl * apNormalizedPowerLHS L a_n a_mc_n η_n η_mc_n γ_n ζ_n ≤ p_dl * 1 :=
        mul_le_mul_of_nonneg_left h (le_of_lt hp)
      _ = p_dl := mul_one p_dl

/-- Under `IsBinaryAssociation`, every unicast association indicator satisfies
$a_{n,u}^2 = a_{n,u}$. -/
theorem isBinaryAssociation_sq_unicast {a : N → U → ℝ} {a_mc : N → M → ℝ}
    (h_bin : IsBinaryAssociation a a_mc) (n : N) (u : U) :
    (a n u) ^ 2 = a n u := by
  rw [isBinaryAssociation_iff] at h_bin
  rcases h_bin.1 n u with h | h <;> simp [h]

/-- Under `IsBinaryAssociation`, every multicast association indicator satisfies
$\bar{a}_{n,m}^2 = \bar{a}_{n,m}$. -/
theorem isBinaryAssociation_sq_multicast {a : N → U → ℝ} {a_mc : N → M → ℝ}
    (h_bin : IsBinaryAssociation a a_mc) (n : N) (m : M) :
    (a_mc n m) ^ 2 = a_mc n m := by
  rw [isBinaryAssociation_iff] at h_bin
  rcases h_bin.2 n m with h | h <;> simp [h]

/-! ### Use-and-Then-Forget (UatF) SINR and SE Derivation (Proposition 1) -/

/-- Unicast UatF self-interference variance cancellation: for circularly symmetric complex Gaussian
channel estimates $\mathbf{\hat{c}}_{n,u} \sim \mathcal{CN}(\mathbf{0}, \gamma_{n,u} \mathbf{I}_L)$
and independent estimation errors
$\mathbf{\tilde{c}}_{n,u} \sim
\mathcal{CN}(\mathbf{0}, (\beta_{n,u} - \gamma_{n,u})\mathbf{I}_L)$,
the sum of the beamforming gain uncertainty $\mathrm{Var}(\|\mathbf{\hat{c}}_{n,u}\|^2) =
L \gamma_{n,u}^2$ and the estimation error variance
$\mathbb{E}[|\mathbf{\tilde{c}}_{n,u}^T \mathbf{\hat{c}}_{n,u}^*|^2] =
L (\beta_{n,u} - \gamma_{n,u}) \gamma_{n,u}$ equals $L \beta_{n,u} \gamma_{n,u}$. -/
theorem uatf_unicast_self_var_add_err_var (L β_nu γ_nu : ℝ) :
    L * γ_nu ^ 2 + L * (β_nu - γ_nu) * γ_nu = L * β_nu * γ_nu := by
  ring

/-- Multicast UatF self-interference variance cancellation: under shared-pilot group estimation
$\mathbf{\hat{t}}_{n,m}$ with variance $\zeta_{n,m} \ne 0$, decomposing $\mathbf{t}_{n,m,k} =
\mathbf{\hat{t}}_{n,m,k} + \mathbf{\tilde{t}}_{n,m,k}$ into the collinear MMSE estimate
$\mathbf{\hat{t}}_{n,m,k}$ (variance $\xi_{n,m,k}$) and the orthogonal estimation error
$\mathbf{\tilde{t}}_{n,m,k}$ (variance $\lambda_{n,m,k} - \xi_{n,m,k}$) yields total per-AP
self-interference variance
$\frac{\xi_{n,m,k}}{\zeta_{n,m}} (L \zeta_{n,m}^2) +
L (\lambda_{n,m,k} - \xi_{n,m,k}) \zeta_{n,m} = L \lambda_{n,m,k} \zeta_{n,m}$. -/
theorem uatf_multicast_self_var_add_err_var (L lam_nmk ξ_nmk ζ_nm : ℝ) (hζ : ζ_nm ≠ 0) :
    (ξ_nmk / ζ_nm) * (L * ζ_nm ^ 2) + L * (lam_nmk - ξ_nmk) * ζ_nm =
      L * lam_nmk * ζ_nm := by
  field_simp
  ring

private lemma uatf_multicast_self_var_add_err_var' (L lam_nmk ξ_nmk ζ_nm : ℝ) :
    L * ξ_nmk * ζ_nm + L * (lam_nmk - ξ_nmk) * ζ_nm = L * lam_nmk * ζ_nm := by
  ring

private lemma uatf_num_pull_L [Fintype N] (p_dl L : ℝ) (g : N → ℝ) (v : N → ℝ) :
    (Real.sqrt p_dl * ∑ n : N, g n * (L * v n)) ^ 2 =
      (Real.sqrt p_dl * L * ∑ n : N, g n * v n) ^ 2 := by
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ ↦ by ring)

private lemma uatf_denom_combine {ι₁ ι₂ : Type*} [Fintype N] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] (p_dl L : ℝ)
    (a₁ : N → ι₁ → ℝ) (a₂ : N → ι₂ → ℝ) (η₁ : N → ι₁ → ℝ) (η₂ : N → ι₂ → ℝ)
    (c_fade : N → ℝ) (v₁ : N → ι₁ → ℝ) (v₂ : N → ι₂ → ℝ) (i : ι₁)
    (ha₁ : ∀ n i', (a₁ n i') ^ 2 = a₁ n i')
    (ha₂ : ∀ n j, (a₂ n j) ^ 2 = a₂ n j) :
    p_dl * (∑ n : N, (a₁ n i) ^ 2 * η₁ n i * (L * c_fade n * v₁ n i)) +
      p_dl * (∑ i' ∈ Finset.univ.erase i, ∑ n : N,
        (a₁ n i') ^ 2 * η₁ n i' * (L * c_fade n * v₁ n i')) +
      p_dl * (∑ j : ι₂, ∑ n : N,
        (a₂ n j) ^ 2 * η₂ n j * (L * c_fade n * v₂ n j)) + 1 =
      p_dl * L * ∑ i' : ι₁, ∑ n : N, a₁ n i' * η₁ n i' * c_fade n * v₁ n i' +
      p_dl * L * ∑ j : ι₂, ∑ n : N, a₂ n j * η₂ n j * c_fade n * v₂ n j + 1 := by
  simp_rw [ha₁, ha₂]
  have h_erase :=
    Finset.add_sum_erase Finset.univ
      (fun i' : ι₁ ↦ ∑ n : N, a₁ n i' * η₁ n i' * (L * c_fade n * v₁ n i'))
      (Finset.mem_univ i)
  have h₁ :
      p_dl * (∑ n : N, a₁ n i * η₁ n i * (L * c_fade n * v₁ n i)) +
      p_dl * (∑ i' ∈ Finset.univ.erase i, ∑ n : N,
        a₁ n i' * η₁ n i' * (L * c_fade n * v₁ n i')) =
      p_dl * L * ∑ i' : ι₁, ∑ n : N, a₁ n i' * η₁ n i' * c_fade n * v₁ n i' := by
    rw [← mul_add, h_erase, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i' _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ ↦ by ring)
  have h₂ :
      p_dl * (∑ j : ι₂, ∑ n : N, a₂ n j * η₂ n j * (L * c_fade n * v₂ n j)) =
      p_dl * L * ∑ j : ι₂, ∑ n : N, a₂ n j * η₂ n j * c_fade n * v₂ n j := by
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ ↦ by ring)
  linarith

/-- Under binary AP-user associations $a_{n,u}, \bar{a}_{n,m} \in \{0, 1\}$, combining the UatF
beamforming uncertainty, channel estimation error variance, inter-user unicast interference
($u' \ne u$), multicast interference, and unit receiver noise variance yields `unicastSINR`. -/
theorem unicastSINR_eq_uatf_quotient [Fintype N] [Fintype U] [Fintype M] [DecidableEq U]
    (p_dl L : ℝ) (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ)
    (h_bin : IsBinaryAssociation a a_mc) (u : U) :
    (Real.sqrt p_dl * ∑ n : N, a n u * Real.sqrt (η n u) * (L * γ n u)) ^ 2 /
      (p_dl * (∑ n : N, (a n u) ^ 2 * η n u *
          (L * (γ n u) ^ 2 + L * (β n u - γ n u) * γ n u)) +
       p_dl * (∑ u' ∈ Finset.univ.erase u, ∑ n : N,
          (a n u') ^ 2 * η n u' * (L * β n u * γ n u')) +
       p_dl * (∑ m : M, ∑ n : N,
          (a_mc n m) ^ 2 * η_mc n m * (L * β n u * ζ n m)) + 1) =
      unicastSINR p_dl L a a_mc η η_mc β γ ζ u := by
  rw [unicastSINR_def]
  congr 1
  · exact uatf_num_pull_L p_dl L (fun n ↦ a n u * Real.sqrt (η n u)) (fun n ↦ γ n u)
  · simp_rw [uatf_unicast_self_var_add_err_var]
    exact uatf_denom_combine p_dl L a a_mc η η_mc (fun n ↦ β n u) γ ζ u
      (isBinaryAssociation_sq_unicast h_bin) (isBinaryAssociation_sq_multicast h_bin)

/-- Under binary AP-user associations $a_{n,u}, \bar{a}_{n,m} \in \{0, 1\}$, combining the
individual-estimate numerator $(\sqrt{p_{\mathrm{dl}}} \sum_n \bar{a}_{n,m}
\sqrt{\bar{\eta}_{n,m}} L \xi_{n,m,k})^2$ with the UatF beamforming uncertainty, estimation error
variance, inter-group multicast interference ($m' \ne m$), unicast interference, and unit noise
variance yields `multicastSINR`. -/
theorem multicastSINR_eq_uatf_quotient [Fintype N] [Fintype U] [Fintype M] [DecidableEq M]
    (p_dl L : ℝ) (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (h_bin : IsBinaryAssociation a a_mc) (m : M) (k : K m) :
    (Real.sqrt p_dl * ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) * (L * ξ n m k)) ^ 2 /
      (p_dl * (∑ n : N, (a_mc n m) ^ 2 * η_mc n m *
          (L * ξ n m k * ζ n m + L * (lam_mc n m k - ξ n m k) * ζ n m)) +
       p_dl * (∑ m' ∈ Finset.univ.erase m, ∑ n : N,
          (a_mc n m') ^ 2 * η_mc n m' * (L * lam_mc n m k * ζ n m')) +
       p_dl * (∑ u : U, ∑ n : N,
          (a n u) ^ 2 * η n u * (L * lam_mc n m k * γ n u)) + 1) =
      multicastSINR p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by
  rw [multicastSINR_def]
  congr 1
  · exact uatf_num_pull_L p_dl L (fun n ↦ a_mc n m * Real.sqrt (η_mc n m)) (fun n ↦ ξ n m k)
  · simp_rw [uatf_multicast_self_var_add_err_var']
    exact uatf_denom_combine p_dl L a_mc a η_mc η (fun n ↦ lam_mc n m k) ζ γ m
      (isBinaryAssociation_sq_multicast h_bin) (isBinaryAssociation_sq_unicast h_bin)

/-- Under binary AP-user associations $a_{n,u}, \bar{a}_{n,m} \in \{0, 1\}$, combining the full
shared-pilot coherent mean gain $L \sqrt{\xi_{n,m,k} \zeta_{n,m}}$ with the UatF variance
decomposition yields `multicastSINRCoherent`. -/
theorem multicastSINRCoherent_eq_uatf_quotient [Fintype N] [Fintype U] [Fintype M] [DecidableEq M]
    (p_dl L : ℝ) (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (h_bin : IsBinaryAssociation a a_mc) (m : M) (k : K m) :
    (Real.sqrt p_dl * ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) *
        (L * Real.sqrt (ξ n m k * ζ n m))) ^ 2 /
      (p_dl * (∑ n : N, (a_mc n m) ^ 2 * η_mc n m *
          (L * ξ n m k * ζ n m + L * (lam_mc n m k - ξ n m k) * ζ n m)) +
       p_dl * (∑ m' ∈ Finset.univ.erase m, ∑ n : N,
          (a_mc n m') ^ 2 * η_mc n m' * (L * lam_mc n m k * ζ n m')) +
       p_dl * (∑ u : U, ∑ n : N,
          (a n u) ^ 2 * η n u * (L * lam_mc n m k * γ n u)) + 1) =
      multicastSINRCoherent p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by
  rw [multicastSINRCoherent_def]
  congr 1
  · exact uatf_num_pull_L p_dl L (fun n ↦ a_mc n m * Real.sqrt (η_mc n m))
      (fun n ↦ Real.sqrt (ξ n m k * ζ n m))
  · simp_rw [uatf_multicast_self_var_add_err_var']
    exact uatf_denom_combine p_dl L a_mc a η_mc η (fun n ↦ lam_mc n m k) ζ γ m
      (isBinaryAssociation_sq_multicast h_bin) (isBinaryAssociation_sq_unicast h_bin)

/-- Non-negativity of `unicastSINR` under non-negative system parameters. -/
theorem unicastSINR_nonneg [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U)
    (hp : 0 ≤ p_dl) (hL : 0 ≤ L)
    (ha : ∀ n u', 0 ≤ a n u') (ha_mc : ∀ n m, 0 ≤ a_mc n m)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hβ : ∀ n, 0 ≤ β n u) (hγ : ∀ n u', 0 ≤ γ n u') (hζ : ∀ n m, 0 ≤ ζ n m) :
    0 ≤ unicastSINR p_dl L a a_mc η η_mc β γ ζ u := by
  rw [unicastSINR_def]
  refine div_nonneg (sq_nonneg _) ?_
  have h1 : 0 ≤ p_dl * L * ∑ u' : U, ∑ n : N, a n u' * η n u' * β n u * γ n u' :=
    mul_nonneg (mul_nonneg hp hL)
      (Finset.sum_nonneg (fun u' _ ↦ Finset.sum_nonneg (fun n _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha n u') (hη n u')) (hβ n)) (hγ n u'))))
  have h2 : 0 ≤ p_dl * L * ∑ m : M, ∑ n : N, a_mc n m * η_mc n m * β n u * ζ n m :=
    mul_nonneg (mul_nonneg hp hL)
      (Finset.sum_nonneg (fun m _ ↦ Finset.sum_nonneg (fun n _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha_mc n m) (hη_mc n m)) (hβ n)) (hζ n m))))
  linarith

/-- Non-negativity of `multicastSINR` under non-negative system parameters. -/
theorem multicastSINR_nonneg [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m)
    (hp : 0 ≤ p_dl) (hL : 0 ≤ L)
    (ha : ∀ n u, 0 ≤ a n u) (ha_mc : ∀ n m', 0 ≤ a_mc n m')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hlam : ∀ n, 0 ≤ lam_mc n m k) (hγ : ∀ n u, 0 ≤ γ n u) (hζ : ∀ n m', 0 ≤ ζ n m') :
    0 ≤ multicastSINR p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by
  rw [multicastSINR_def]
  refine div_nonneg (sq_nonneg _) ?_
  have h1 : 0 ≤ p_dl * L * ∑ m' : M, ∑ n : N, a_mc n m' * η_mc n m' * lam_mc n m k * ζ n m' :=
    mul_nonneg (mul_nonneg hp hL)
      (Finset.sum_nonneg (fun m' _ ↦ Finset.sum_nonneg (fun n _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha_mc n m') (hη_mc n m')) (hlam n)) (hζ n m'))))
  have h2 : 0 ≤ p_dl * L * ∑ u : U, ∑ n : N, a n u * η n u * lam_mc n m k * γ n u :=
    mul_nonneg (mul_nonneg hp hL)
      (Finset.sum_nonneg (fun u _ ↦ Finset.sum_nonneg (fun n _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (ha n u) (hη n u)) (hlam n)) (hγ n u))))
  linarith

/-- Non-negativity of `spectralEfficiency` for $0 \le \tau \le T$ and $\mathrm{sinr} \ge 0$. -/
theorem spectralEfficiency_nonneg (T τ sinr : ℝ)
    (hτ : 0 ≤ τ) (hT : τ ≤ T) (h_sinr : 0 ≤ sinr) :
    0 ≤ spectralEfficiency T τ sinr := by
  rw [spectralEfficiency_def]
  have h_sub : 0 ≤ T - τ := sub_nonneg.mpr hT
  have h_T_nonneg : 0 ≤ T := le_trans hτ hT
  have h_log_nonneg : 0 ≤ Real.log (1 + sinr) :=
    Real.log_nonneg (by linarith)
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Strict monotonicity of `spectralEfficiency` with respect to $\mathrm{sinr} > -1$ when
$0 \le \tau < T$. -/
theorem spectralEfficiency_strictMono {T τ sinr₁ sinr₂ : ℝ}
    (hτ : 0 ≤ τ) (hT : τ < T) (h₁ : -1 < sinr₁) (h₁₂ : sinr₁ < sinr₂) :
    spectralEfficiency T τ sinr₁ < spectralEfficiency T τ sinr₂ := by
  rw [spectralEfficiency_def, spectralEfficiency_def]
  have h_T_pos : 0 < T := lt_of_le_of_lt hτ hT
  have h_pref_pos : 0 < (T - τ) / T := div_pos (sub_pos.mpr hT) h_T_pos
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_lt : Real.log (1 + sinr₁) < Real.log (1 + sinr₂) :=
    Real.log_lt_log (by linarith) (by linarith)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h_log_lt h_log2_pos) h_pref_pos

/-- Non-negativity of the unicast spectral efficiency $\mathrm{SE}_u \ge 0$. -/
theorem unicastSE_nonneg [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U)
    (hτ : 0 ≤ τ) (hT : τ ≤ T) (hp : 0 ≤ p_dl) (hL : 0 ≤ L)
    (ha : ∀ n u', 0 ≤ a n u') (ha_mc : ∀ n m, 0 ≤ a_mc n m)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hβ : ∀ n, 0 ≤ β n u) (hγ : ∀ n u', 0 ≤ γ n u') (hζ : ∀ n m, 0 ≤ ζ n m) :
    0 ≤ unicastSE T τ p_dl L a a_mc η η_mc β γ ζ u := by
  rw [unicastSE_def]
  exact spectralEfficiency_nonneg T τ _ hτ hT
    (unicastSINR_nonneg p_dl L a a_mc η η_mc β γ ζ u hp hL ha ha_mc hη hη_mc hβ hγ hζ)

/-- Non-negativity of the multicast spectral efficiency $\mathrm{SE}_{m,k} \ge 0$. -/
theorem multicastSE_nonneg [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m)
    (hτ : 0 ≤ τ) (hT : τ ≤ T) (hp : 0 ≤ p_dl) (hL : 0 ≤ L)
    (ha : ∀ n u, 0 ≤ a n u) (ha_mc : ∀ n m', 0 ≤ a_mc n m')
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hlam : ∀ n, 0 ≤ lam_mc n m k) (hγ : ∀ n u, 0 ≤ γ n u) (hζ : ∀ n m', 0 ≤ ζ n m') :
    0 ≤ multicastSE T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by
  rw [multicastSE_def]
  exact spectralEfficiency_nonneg T τ _ hτ hT
    (multicastSINR_nonneg p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k
      hp hL ha ha_mc hη hη_mc hlam hγ hζ)

/-! ### Discrepancy Analysis for Shared-Pilot Multicast Coherent Gain -/

/-- Under shared-pilot multicast training, the product $\xi_{n,m,k} \zeta_{n,m}$ equals the square
of the sum of cross-correlations
$\sum_{t \in \mathcal{K}_m} \frac{\tau p_{\mathrm{ul}} \lambda_{n,m,k} \lambda_{n,m,t}}
{\tau p_{\mathrm{ul}} \sum_{s \in \mathcal{K}_m} \lambda_{n,m,s} + 1}$. -/
theorem multicastEstVar_prod_eq_sq {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (h_tp : 0 ≤ τ * p_ul) :
    multicastUserEstVar τ p_ul lam_nm k * multicastGroupEstVar τ p_ul lam_nm =
      (∑ t : K m,
        τ * p_ul * lam_nm k * lam_nm t / (τ * p_ul * (∑ s : K m, lam_nm s) + 1)) ^ 2 := by
  rw [multicastGroupEstVar_eq τ p_ul lam_nm h_tp, multicastUserEstVar_def]
  have h_sum :
      (∑ t : K m,
        τ * p_ul * lam_nm k * lam_nm t / (τ * p_ul * (∑ s : K m, lam_nm s) + 1)) =
      τ * p_ul * lam_nm k * (∑ t : K m, lam_nm t) /
        (τ * p_ul * (∑ s : K m, lam_nm s) + 1) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [h_sum]
  ring

/-- Under shared-pilot multicast training
$\mathbf{\hat{t}}_{n,m} = \sum_{t \in \mathcal{K}_m} \mathbf{\hat{t}}_{n,m,t}$, the coherent mean
precoding gain $\mathbb{E}[\mathbf{t}_{n,m,k}^T \mathbf{\hat{t}}_{n,m}^*] =
L \sqrt{\xi_{n,m,k} \zeta_{n,m}}$ equals
$L \sum_{t \in \mathcal{K}_m} \frac{\tau p_{\mathrm{ul}} \lambda_{n,m,k} \lambda_{n,m,t}}
{\tau p_{\mathrm{ul}} \sum_{s \in \mathcal{K}_m} \lambda_{n,m,s} + 1}$. -/
theorem multicastCoherentMeanGain_eq_sum {m : M} [Fintype (K m)] (L τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m)
    (h_tp : 0 ≤ τ * p_ul) (h_lam_k : 0 ≤ lam_nm k) (h_sum : 0 ≤ ∑ s : K m, lam_nm s) :
    L * Real.sqrt (multicastUserEstVar τ p_ul lam_nm k * multicastGroupEstVar τ p_ul lam_nm) =
      L * ∑ t : K m,
        (τ * p_ul * lam_nm k * lam_nm t / (τ * p_ul * (∑ s : K m, lam_nm s) + 1)) := by
  rw [multicastEstVar_prod_eq_sq τ p_ul lam_nm k h_tp]
  have h_nonneg :
      0 ≤ ∑ t : K m,
        τ * p_ul * lam_nm k * lam_nm t / (τ * p_ul * (∑ s : K m, lam_nm s) + 1) := by
    have h_eq :
        (∑ t : K m,
          τ * p_ul * lam_nm k * lam_nm t / (τ * p_ul * (∑ s : K m, lam_nm s) + 1)) =
        τ * p_ul * lam_nm k * (∑ t : K m, lam_nm t) /
          (τ * p_ul * (∑ s : K m, lam_nm s) + 1) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [h_eq]
    positivity
  rw [Real.sqrt_sq h_nonneg]

/-- When a multicast group has a single user ($|\mathcal{K}_m| = 1$, modeled by
`[Subsingleton (K m)]`), the aggregate group estimate variance $\zeta_{n,m}$ equals the individual
user estimate variance $\xi_{n,m,k}$. -/
theorem multicastGroupEstVar_eq_userEstVar_of_subsingleton {m : M} [Fintype (K m)]
    [Subsingleton (K m)] (τ p_ul : ℝ) (lam_nm : K m → ℝ) (k : K m) (h_tp : 0 ≤ τ * p_ul) :
    multicastGroupEstVar τ p_ul lam_nm = multicastUserEstVar τ p_ul lam_nm k := by
  rw [multicastGroupEstVar_eq τ p_ul lam_nm h_tp, multicastUserEstVar_def,
    Fintype.sum_subsingleton _ k]

/-- When $|\mathcal{K}_m| = 1$ (`[Subsingleton (K m)]`), `multicastSINRCoherent` coincides with
`multicastSINR` for the true MMSE estimator variances $\xi_{n,m,k}$ and $\zeta_{n,m}$. -/
theorem multicastSINRCoherent_eq_multicastSINR_of_subsingleton
    [Fintype N] [Fintype U] [Fintype M] {m : M} [Fintype (K m)] [Subsingleton (K m)]
    (τ p_ul p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m' : M, K m' → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m' : M, K m' → ℝ) (ζ : N → M → ℝ)
    (k : K m) (h_tp : 0 ≤ τ * p_ul) (h_lam : ∀ n : N, 0 ≤ lam_mc n m k)
    (hξ : ∀ n : N, ξ n m k = multicastUserEstVar τ p_ul (lam_mc n m) k)
    (hζ : ∀ n : N, ζ n m = multicastGroupEstVar τ p_ul (lam_mc n m)) :
    multicastSINRCoherent p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k =
      multicastSINR p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by
  rw [multicastSINRCoherent_def, multicastSINR_def]
  congr 2; congr 1
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  have h_eq : ζ n m = ξ n m k := by
    rw [hζ n, hξ n,
      multicastGroupEstVar_eq_userEstVar_of_subsingleton τ p_ul (lam_mc n m) k h_tp]
  have h_ξ_nonneg : 0 ≤ ξ n m k := by
    rw [hξ n]
    refine multicastUserEstVar_nonneg τ p_ul (lam_mc n m) k h_tp ?_
    rw [Fintype.sum_subsingleton _ k]
    exact h_lam n
  rw [h_eq, ← sq, Real.sqrt_sq h_ξ_nonneg]

/-- Concrete multi-user counterexample (`K m = Fin 2` with two users in the multicast group sharing
a pilot, valid pilot budget $|U| + |M| = 2 \le \tau = 2 < T = 4$, positive large-scale fading
$\beta = \lambda_{n,m,k} = 1$, $p_{\mathrm{ul}} = 1/2$, $p_{\mathrm{dl}} = 1$, $L = 1$,
$\eta = \bar{\eta} = 1/4$, satisfying Equation (7) per-AP power $11/24 \le 1$):
`multicastSINRCoherent` is strictly larger than `multicastSINR` (specifically
`multicastSINRCoherent = 4 * multicastSINR`). -/
theorem multicastSINRCoherent_gt_multicastSINR_counterexample :
    let K_fn : Unit → Type := fun _ ↦ Fin 2
    let β : Unit → Unit → ℝ := fun _ _ ↦ 1
    let lam_mc : Unit → ∀ m : Unit, K_fn m → ℝ := fun _ _ _ ↦ 1
    let γ : Unit → Unit → ℝ := fun n u ↦ unicastEstVar 2 (1 / 2) (β n u)
    let ξ : Unit → ∀ m : Unit, K_fn m → ℝ :=
      fun n m k ↦ multicastUserEstVar 2 (1 / 2) (lam_mc n m) k
    let ζ : Unit → Unit → ℝ :=
      fun n m ↦ multicastGroupEstVar 2 (1 / 2) (lam_mc n m)
    let a : Unit → Unit → ℝ := fun _ _ ↦ 1
    let a_mc : Unit → Unit → ℝ := fun _ _ ↦ 1
    let η : Unit → Unit → ℝ := fun _ _ ↦ 1 / 4
    let η_mc : Unit → Unit → ℝ := fun _ _ ↦ 1 / 4
    Fintype.card Unit + Fintype.card Unit ≤ 2 ∧
    (2 : ℝ) < 4 ∧
    IsBinaryAssociation a a_mc ∧
    apNormalizedPowerLHS 1 (a ()) (a_mc ()) (η ()) (η_mc ()) (γ ()) (ζ ()) ≤ 1 ∧
    multicastSINR (K := K_fn) 1 1 a a_mc η η_mc lam_mc γ ξ ζ () 0 <
      multicastSINRCoherent (K := K_fn) 1 1 a a_mc η η_mc lam_mc γ ξ ζ () 0 ∧
    multicastSINRCoherent (K := K_fn) 1 1 a a_mc η η_mc lam_mc γ ξ ζ () 0 =
      4 * multicastSINR (K := K_fn) 1 1 a a_mc η η_mc lam_mc γ ξ ζ () 0 := by
  dsimp only
  have h_sum2 : (∑ _t : Fin 2, (1 : ℝ)) = 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h_sum1 : ∀ f : Unit → ℝ, (∑ u : Unit, f u) = f () := fun f ↦ Fintype.sum_unique f
  have h_bin : IsBinaryAssociation (fun _ _ : Unit ↦ (1 : ℝ)) (fun _ _ : Unit ↦ (1 : ℝ)) :=
    (isBinaryAssociation_iff _ _).mpr ⟨fun _ _ ↦ Or.inr rfl, fun _ _ ↦ Or.inr rfl⟩
  refine ⟨by norm_num, by norm_num, h_bin, ?_, ?_, ?_⟩
  · simp only [apNormalizedPowerLHS_def, unicastEstVar_def, multicastGroupEstVar_def,
      h_sum2, h_sum1]
    norm_num
  · simp only [multicastSINR_def, multicastSINRCoherent_def, unicastEstVar_def,
      multicastUserEstVar_def, multicastGroupEstVar_def]
    simp_rw [h_sum2, h_sum1]
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one,
      show (1 : ℝ) * 1 ^ 2 / (1 * 2 + 1) * ((1 * 2) ^ 2 / (1 * 2 + 1)) = (2 / 3 : ℝ) ^ 2 by
        norm_num,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · simp only [multicastSINR_def, multicastSINRCoherent_def, unicastEstVar_def,
      multicastUserEstVar_def, multicastGroupEstVar_def]
    simp_rw [h_sum2, h_sum1]
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one,
      show (1 : ℝ) * 1 ^ 2 / (1 * 2 + 1) * ((1 * 2) ^ 2 / (1 * 2 + 1)) = (2 / 3 : ℝ) ^ 2 by
        norm_num,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num

end DownlinkSignals

end Papers.arxiv_2410_03506

end
